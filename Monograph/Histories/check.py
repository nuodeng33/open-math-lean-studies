"""Rebuild and replay the degree-32 labelled history package on a checked core."""

from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "Legacy4371"
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
import verify as base

AUDIT = "Histories.Audit"
ROOT = "Histories.Main"
CORE_PIN = "987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c"
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)$", re.M)
ALL = re.compile(r"^import all (Histories\.\w+)$", re.M)


def source_graph():
    files = {"Histories." + p.stem: p for p in sorted(HERE.glob("*.lean"))}
    sources = {m: base.read(p).decode() for m, p in files.items()}
    imports = {}
    for mod, src in sources.items():
        base.require(not base.FORBIDDEN.search(src), f"{mod}: forbidden construction")
        imports[mod] = {m for m in IMPORT.findall(src) if m.startswith("Histories.")}
        base.require(imports[mod] <= set(files), f"{mod}: missing local source")
    base.require(sorted(ALL.findall(sources[AUDIT])) == sorted(set(files) - {AUDIT}),
                 "the audit must import all local modules")
    reached, todo = set(), [ROOT]
    while todo:
        m = todo.pop()
        if m not in reached:
            reached.add(m)
            todo.extend(imports[m])
    base.require(reached == set(files) - {AUDIT}, "Main does not reach every proof module")
    return files, list(TopologicalSorter(imports).static_order())


def fingerprints(files):
    return {mod: base.source_hash(p) for mod, p in files.items()}


def core_environment(build):
    rels = list(base.sources().values())
    for rel in rels:
        obj = build / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        base.require(obj.is_file(), f"missing compiled core object: {rel}")
    rels += [Path(p) for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py")]
    hashes = {p.as_posix(): base.source_hash(CORE / p) for p in rels}
    digest = hashlib.sha256(json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode())
    base.require(digest.hexdigest() == CORE_PIN, "unexpected Legacy4371 source bundle")
    for p in rels:
        base.require(base.source_hash(build / p) == hashes[p.as_posix()], f"core drift: {p}")
    env = dict(base.ENV, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    lean_path = base.run(build, ["lake", "env", "printenv", "LEAN_PATH"], env=env).strip()
    paths = [Path(p).resolve() for p in lean_path.split(os.pathsep)]
    base.require((build / ".lake/build/lib/lean").resolve() in paths, "missing core LEAN_PATH")
    bin_dir = paths[-1].parents[1] / "bin"
    base.require((bin_dir / "lean").is_file() and (bin_dir / "leanchecker").is_file(),
                 f"Lean tools not found at {bin_dir}")
    return dict(env, PATH=str(bin_dir) + os.pathsep + env["PATH"], LEAN_PATH=lean_path)


def inspect(out, files):
    modules = {m: int(n) for m, n in re.findall(r"^MODULE (\S+) (\d+)$", out, re.M)}
    base.require(set(modules) == set(files) - {AUDIT}, "incomplete module audit")
    rows = [json.loads(line[5:]) for line in out.splitlines() if line.startswith("DECL ")]
    base.require(Counter(r["module"] for r in rows) == Counter(modules),
                 "incomplete declaration audit")
    printed = base.PRINTED.findall(out)
    base.require(len(printed) == len(rows) > 0, "missing axiom reports")
    seen = set()
    for row, (name, text) in zip(rows, printed):
        deps = sorted(s.strip() for s in text.split(",") if s.strip())
        key = row["module"], row["name"]
        base.require(key not in seen and row["name"] == name and sorted(row["axioms"]) == deps
                     and set(deps) <= base.ALLOWED, f"invalid declaration: {key}")
        seen.add(key)
    lines = ["module\tline\tdeclaration\taxioms\tdirect_local_constants"]
    for mod, path in sorted(files.items()):
        for line, ident in base.named(path):
            found = [r for r in rows if r["module"] == mod and r["line"] == line and r["theorem"]
                     and (r["name"] == ident or r["name"].endswith("." + ident))]
            base.require(len(found) == 1, f"missing or duplicate theorem: {mod}:{line} {ident}")
            r = found[0]
            lines.append("\t".join([mod, str(line), r["name"], ",".join(r["axioms"]) or "-",
                                    ",".join(r["uses"]) or "-"]))
    return rows, lines


def verify(work, build, replay_lock):
    files, order = source_graph()
    before = fingerprints(files)
    env = core_environment(build)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    version = base.run(work, ["lean", "--version"], env=env)
    base.require("version 4.37.1," in version and base.LEAN in version, "unexpected compiler")
    (work / "Histories").mkdir()
    for mod in order:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        shutil.copyfile(files[mod], work / rel)
        print("Checking", mod, flush=True)
        out = base.run(work, ["lean", "--trust=0", "-DwarningAsError=true",
                              "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                              "-o", str(rel.with_suffix(".olean")), str(rel)], env=env)
        if mod == AUDIT:
            rows, lines = inspect(out, files)
        else:
            base.require(not out.strip(), f"{mod}: unexpected compiler output {out[:300]}")
    lock = ["flock", str(replay_lock)] if replay_lock else []
    replay = []
    for mod in order:
        print("Replaying", mod, flush=True)
        raw = base.run(work, lock + ["leanchecker", "-v", mod], env=env)
        found = re.findall(r"^replaying (\S+)$", raw, re.M)
        base.require(found == [mod], f"unexpected replay coverage for {mod}: {found}")
        replay.extend(found)
    replay.sort()
    base.require(replay == sorted(files), "incomplete replay")
    base.require(fingerprints(files) == before, "source drift during check")
    for mod, path in files.items():
        base.require(base.source_hash(work / "Histories" / path.name) == before[mod],
                     f"source drift at {mod}")
    payload = dict(research_snapshot=base.PIN, core_source_sha256=CORE_PIN,
                   lean=base.LEAN, mathlib=base.MATHLIB, trust=0, replayed=replay,
                   compiler_threads=1, replay_threads=1, replay_batch_size=1,
                   check_script_sha256=base.source_hash(Path(__file__)), sha256=before,
                   named_proofs=len(lines)-1, print_axioms=len(rows),
                   axioms=sorted({ax for r in rows for ax in r["axioms"]}))
    print(f"{len(replay)} modules, {len(rows)} declarations, {len(lines)-1} named proofs.",
          flush=True)
    return {"AUDIT.json": json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False)+"\n",
            "DECLARATIONS.tsv": "\n".join(lines)+"\n"}, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-build", type=Path, required=True,
                        help="verified Legacy4371 tree retained by verify.py --build-dir")
    parser.add_argument("--build-dir", type=Path, help="retain the new build in a fresh directory")
    parser.add_argument("--replay-lock", type=Path,
                        help="coordinate memory use by holding this flock during each replay")
    parser.add_argument("--record", action="store_true", help="write the two audit snapshots")
    parser.add_argument("--report", type=Path, help="write a separate full declaration log")
    args = parser.parse_args()
    build = args.core_build.resolve(strict=True)
    lock = args.replay_lock.resolve() if args.replay_lock else None
    if args.build_dir:
        work = args.build_dir.resolve()
        work.mkdir(parents=True, exist_ok=True)
        base.require(not any(work.iterdir()), "choose an empty build directory")
        result, rows = verify(work, build, lock)
    else:
        with tempfile.TemporaryDirectory(prefix="histories-") as temp:
            result, rows = verify(Path(temp).resolve(), build, lock)
    for name, text in result.items():
        if args.record:
            (HERE / name).write_bytes(text.encode())
        else:
            base.require(base.read(HERE / name) == text.encode(), f"{name} differs")
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
