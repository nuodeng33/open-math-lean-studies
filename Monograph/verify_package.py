"""Rebuild and replay a named proof package against the verified Legacy4371 core."""
from __future__ import annotations

from collections import Counter
from graphlib import TopologicalSorter
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CORE = ROOT / 'Legacy4371'
sys.dont_write_bytecode = True
sys.path.insert(0, str(CORE))
import verify as base

IMPORTS = re.compile(r"^(?:public )?import (?:all )?([\w.]+)$", re.M)


def graph(here):
    prefix = here.name + "."
    audit = prefix + "Audit"
    files = {prefix + p.stem: p for p in sorted(here.glob("*.lean"))}
    base.require(audit in files and len(files) > 1, "missing audit or proof modules")
    imports = {}
    for mod, path in files.items():
        text = base.read(path).decode()
        base.require(not base.FORBIDDEN.search(text), f"forbidden construction: {mod}")
        imports[mod] = {m for m in IMPORTS.findall(text)
                        if m.startswith(prefix)}
        base.require(imports[mod] <= set(files), f"missing import in {mod}")
    full = re.findall(r"^import all ([\w.]+)$", base.read(files[audit]).decode(), re.M)
    base.require(sorted(full) == sorted(set(files) - {audit}), "audit must import all local modules")
    return files, list(TopologicalSorter({k: sorted(v) for k, v in imports.items()}).static_order())


def fingerprint(files):
    return {mod: base.source_hash(p) for mod, p in files.items()}


def core_environment(build):
    base.check_pins(build)
    modules = base.sources()
    hashes = {}
    for rel in [*modules.values(), *(Path(p) for p in (
            "lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py"))]:
        digest = base.source_hash(CORE / rel)
        base.require(base.source_hash(build / rel) == digest, f"core source differs: {rel}")
        hashes[rel.as_posix()] = digest
    for mod, rel in modules.items():
        obj = build / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        base.require(obj.is_file(), f"core object missing: {mod}")
    program = ("import json,os; print(json.dumps({k:os.environ[k] for k in "
               "['PATH','LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LD_LIBRARY_PATH'] "
               "if k in os.environ}))")
    additions = json.loads(base.run(build, ["lake", "env", sys.executable, "-c", program]))
    key = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    return dict(base.ENV, **additions), hashlib.sha256(key).hexdigest()


def check_output(output, files, audit):
    expected = {m: int(n) for m, n in re.findall(r"^MODULE (\S+) (\d+)$", output, re.M)}
    base.require(set(expected) == set(files) - {audit}, "incomplete import coverage")
    rows = [json.loads(line[5:]) for line in output.splitlines() if line.startswith("DECL ")]
    base.require(Counter(d["module"] for d in rows) == Counter(expected), "declaration counts")
    printed = base.PRINTED.findall(output)
    base.require(len(printed) == len(rows) > 0, "missing axiom results")
    seen = set()
    for row, (name, raw) in zip(rows, printed):
        deps = sorted(a.strip() for a in raw.split(",") if a.strip())
        key = row["module"], name
        base.require(key not in seen and row["name"] == name
                     and sorted(row["axioms"]) == deps and set(deps) <= base.ALLOWED,
                     f"invalid result for {key}")
        seen.add(key)
    proofs = ["module\tline\tdeclaration\taxioms\tdirect_local_constants"]
    for mod, path in sorted(files.items()):
        for line, ident in base.named(path):
            matches = [x for x in rows if x["module"] == mod and x["line"] == line and x["theorem"]
                       and (x["name"] == ident or x["name"].endswith("." + ident))]
            base.require(len(matches) == 1, f"missing or ambiguous target: {mod}:{line} {ident}")
            x = matches[0]
            proofs.append("\t".join([mod, str(line), x["name"], ",".join(x["axioms"]) or "-",
                                     ",".join(x["uses"]) or "-"]))
    return rows, proofs


def verify(here, work, build):
    files, order = graph(here)
    audit = here.name + ".Audit"
    initial = fingerprint(files)
    env, core_sha = core_environment(build)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    version = base.run(work, ["lean", "--version"], env=env)
    base.require("version 4.37.1," in version and base.LEAN in version, "unexpected Lean compiler")
    (work / here.name).mkdir()
    for mod in order:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        shutil.copyfile(files[mod], work / rel)
        print("Checking", mod, flush=True)
        output = base.run(work, ["lean", "--trust=0", "-DwarningAsError=true",
                                 "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-o", str(rel.with_suffix(".olean")), str(rel)],
                          env=env)
        if mod == audit:
            rows, proofs = check_output(output, files, audit)
        else:
            base.require(not output.strip(), f"unexpected diagnostic in {mod}: {output[:500]}")
    replay = []
    # Release each checked module's environment before loading the next.
    for mod in order:
        print("Replaying", mod, flush=True)
        cmd = ["leanchecker", "-v", mod]
        if lock := os.environ.get("MF25_REPLAY_LOCK"):
            cmd = ["flock", lock, *cmd]
        out = base.run(work, cmd, env=env)
        matches = re.findall(r"^replaying (\S+)$", out, re.M)
        base.require(matches == [mod], f"unexpected replay list for {mod}: {matches}")
        replay.extend(matches)
    replay.sort()
    base.require(replay == sorted(files), f"replay mismatch: {set(files) ^ set(replay)}")
    base.require(fingerprint(files) == initial, "source changed during verification")
    for mod in files:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        base.require(base.source_hash(work / rel) == initial[mod], f"changed during build: {rel}")
    payload = {
        "research_snapshot": base.PIN, "core_source_sha256": core_sha,
        "lean": base.LEAN, "mathlib": base.MATHLIB, "trust": 0,
        "replayed": replay, "check_script_sha256": base.source_hash(Path(__file__)),
        "sha256": initial, "named_proofs": len(proofs)-1,
        "print_axioms": len(rows), "axioms": sorted({a for d in rows for a in d["axioms"]})}
    print(f"Replayed {len(replay)} modules. {len(rows)} constants. {len(proofs)-1} named proofs.",
          flush=True)
    return {"AUDIT.json": json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            "DECLARATIONS.tsv": "\n".join(proofs) + "\n"}, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", help="name of a proof folder next to this verifier")
    parser.add_argument("--build-dir", type=Path, help="keep objects in a new proof directory")
    parser.add_argument("--packages", type=Path, default=CORE / ".lake/packages")
    parser.add_argument("--originals", type=Path, default=CORE.parents[1] / "MatrixFormal")
    parser.add_argument("--core-build", type=Path,
                        help="reuse an already verified build retained with verify.py --build-dir")
    parser.add_argument("--record", action="store_true", help="write the verification snapshot")
    parser.add_argument("--report", type=Path, help="save all constant dependencies as JSON")
    args = parser.parse_args()
    base.require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", args.package), "invalid package name")
    here = ROOT / args.package
    graph(here)
    with tempfile.TemporaryDirectory(prefix=here.name + "-") as tmp:
        work = Path(tmp).resolve()
        if args.core_build:
            build = args.core_build.resolve(strict=True)
        else:
            build = work / "core"
            base.run(CORE, [sys.executable, "-B", "verify.py", "--build-dir", str(build),
                            "--originals", str(args.originals.resolve(strict=True)),
                            "--packages", str(args.packages.resolve(strict=True))])
        # Place all proof outputs in a separate, fresh directory.
        proofs = args.build_dir.resolve() if args.build_dir else work / "proofs"
        proofs.mkdir(parents=True, exist_ok=True)
        base.require(not any(proofs.iterdir()), "proof build directory is not empty")
        result, rows = verify(here, proofs, build)
    for name, data in result.items():
        if args.record:
            (here / name).write_bytes(data.encode())
        else:
            base.require(base.read(here / name) == data.encode(), f"{name} mismatch")
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
