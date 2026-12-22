"""Check HistoryIndex on the two already verified upstream build directories."""

from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import history_index as reference

HERE = Path(__file__).resolve().parent
HIST = HERE.parent / "Histories"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("histories_upstream", HIST / "check.py")
hist = importlib.util.module_from_spec(spec)
spec.loader.exec_module(hist)

base = hist.base
require = base.require
AUDIT = "HistoryIndex.Audit"
ROOT = "HistoryIndex.Main"
HIST_PIN = "5ef3a712be25b0528ab56c3499bec1896faa8470d054a7d7d39b996d8e2ddc53"
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)$", re.M)


def aggregate(hashes):
    text = json.dumps(hashes, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def upstream(build):
    files, _ = hist.source_graph()
    hashes = hist.fingerprints(files)
    snapshot = json.loads(base.read(HIST / "AUDIT.json"))
    sources = {p.name: hashes[m] for m, p in files.items()}
    sources["check.py"] = base.source_hash(HIST / "check.py")
    require(aggregate(sources) == HIST_PIN, "unexpected Histories source bundle")
    require(snapshot["sha256"] == hashes and snapshot["replayed"] == sorted(files)
            and snapshot["check_script_sha256"] == sources["check.py"]
            and snapshot["core_source_sha256"] == hist.CORE_PIN
            and snapshot["trust"] == 0, "inconsistent Histories audit")
    for mod, p in files.items():
        src = build / "Histories" / p.name
        require(src.with_suffix(".olean").is_file(), f"missing verified object: {mod}")
        require(base.source_hash(src) == hashes[mod], f"upstream source drift: {mod}")
    records = {p: base.source_hash(HIST / p) for p in ("AUDIT.json", "DECLARATIONS.tsv")}
    return sources, records


def graph():
    files = {"HistoryIndex." + p.stem: p for p in sorted(HERE.glob("*.lean"))}
    deps = {}
    for m, p in files.items():
        src = base.read(p).decode("utf-8")
        require(not base.FORBIDDEN.search(src), f"forbidden construction: {m}")
        deps[m] = {x for x in IMPORT.findall(src) if x.startswith("HistoryIndex.")}
        require(deps[m] <= set(files), f"missing local source: {m}")
    imports = re.findall(r"^import all (HistoryIndex\.\w+)$",
                         base.read(files[AUDIT]).decode("utf-8"), re.M)
    require(sorted(imports) == sorted(set(files) - {AUDIT}), "incomplete audit imports")
    require(not list(base.named(files[AUDIT])), "audit module must contain no named theorem")
    visited, todo = set(), [ROOT]
    while todo:
        node = todo.pop()
        if node not in visited:
            visited.add(node)
            todo.extend(deps[node])
    require(visited == set(files) - {AUDIT}, "Main does not reach all proof modules")
    return files, list(TopologicalSorter(deps).static_order())


def compare_enumeration(out):
    """Compare the Lean table and product flags against monomial search."""
    actual = [json.loads(s[4:]) for s in out.splitlines() if s.startswith("ROW ")]
    extra = [json.loads(s[6:]) for s in out.splitlines() if s.startswith("EXTRA ")]
    rows = reference.entries()
    want = [[[list(pair) for pair in h], r.bound] for h, r in rows]
    require(actual == want, "Lean table and monomial enumeration differ")
    want_extra = [[[r.after, list(r.extra)],
                   [r.kind, [r.status != "new", r.status != "old"]]]
                  for _, r in rows if r.extra]
    require(extra == want_extra, "Lean placements or old/new flags differ")
    return rows


def source_hashes(files):
    src = {p.name: base.source_hash(p) for p in files.values()}
    for name in ("check.py", "history_index.py"):
        src[name] = base.source_hash(HERE / name)
    return src


def verify(work, core, upstream_build, lock):
    files, order = graph()
    initial = source_hashes(files)
    hs, records = upstream(upstream_build)
    env = hist.core_environment(core)
    env["LEAN_PATH"] = os.pathsep.join((str(work), str(upstream_build), env["LEAN_PATH"]))
    env["LEAN_NUM_THREADS"] = "1"
    version = base.run(work, ["lean", "--version"], env=env)
    require("version 4.37.1," in version and base.LEAN in version, "unexpected compiler")
    (work / "HistoryIndex").mkdir()
    for m in order:
        src = Path(*m.split(".")).with_suffix(".lean")
        shutil.copyfile(files[m], work / src)
        print("Checking", m, flush=True)
        out = base.run(work, ["lean", "--trust=0", "-DwarningAsError=true",
                              "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                              "-o", str(src.with_suffix(".olean")), str(src)], env=env)
        if m == AUDIT:
            # The shared parser takes exactly the modules with proof constants.
            decls, lines = hist.inspect(out, {p: f for p, f in files.items() if p != AUDIT})
            table = compare_enumeration(out)
        else:
            require(not out.strip(), f"unexpected compiler output in {m}: {out[:300]}")

    replayed = []
    prefix = ["flock", str(lock)] if lock else []
    for m in order:
        print("Replaying", m, flush=True)
        raw = base.run(work, prefix + ["leanchecker", "-v", m], env=env)
        names = re.findall(r"^replaying (\S+)$", raw, re.M)
        require(names == [m], f"replay coverage for {m}: {names}")
        replayed.extend(names)
    require(sorted(replayed) == sorted(files), "incomplete replay")
    require(source_hashes(files) == initial, "source drift during check")
    require(upstream(upstream_build) == (hs, records), "upstream drift during check")
    for p in files.values():
        require(base.source_hash(work / "HistoryIndex" / p.name) == initial[p.name],
                f"changed copy: {p.name}")
    snapshot = dict(
        research_snapshot=base.PIN, lean=base.LEAN, mathlib=base.MATHLIB,
        core_source_sha256=hist.CORE_PIN, histories_source_sha256=HIST_PIN,
        histories_sources=hs, histories_records=records,
        source_sha256=aggregate(initial), sources=initial,
        compiler_threads=1, replay_threads=1, replay_batch_size=1, trust=0,
        replayed=sorted(replayed), named_proofs=len(lines)-1, print_axioms=len(decls),
        axioms=sorted({ax for r in decls for ax in r["axioms"]}),
        histories=len(table), classes=Counter(r.kind for _, r in table),
        bounds=Counter(str(r.bound) for _, r in table),
        products=Counter(r.status for _, r in table if r.extra))
    print(f"{len(replayed)} modules, {len(decls)} declarations, {len(lines)-1} named proofs, "
          f"{len(table)} histories.", flush=True)
    return {"HISTORIES.tsv": reference.render(table),
            "DECLARATIONS.tsv": "\n".join(lines)+"\n",
            "AUDIT.json": json.dumps(snapshot, indent=2, sort_keys=True, ensure_ascii=False)+"\n"}, decls


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core-build", required=True, type=Path, help="verified Legacy4371 build")
    p.add_argument("--histories-build", required=True, type=Path, help="verified Histories build")
    p.add_argument("--build-dir", type=Path, help="retain this new build in an empty directory")
    p.add_argument("--replay-lock", type=Path, help="acquire this flock during each checker run")
    p.add_argument("--report", type=Path, help="save full declaration dependencies separately")
    p.add_argument("--record", action="store_true", help="write all three package audit snapshots")
    args = p.parse_args()
    core = args.core_build.resolve(strict=True)
    upstream_build = args.histories_build.resolve(strict=True)
    lock = args.replay_lock.resolve() if args.replay_lock else None
    if args.build_dir:
        work = args.build_dir.resolve()
        work.mkdir(parents=True, exist_ok=True)
        require(not any(work.iterdir()), "choose an empty build directory")
        result, decls = verify(work, core, upstream_build, lock)
    else:
        with tempfile.TemporaryDirectory(prefix="history-index-") as tmp:
            result, decls = verify(Path(tmp).resolve(), core, upstream_build, lock)
    for name, text in result.items():
        if args.record:
            (HERE / name).write_bytes(text.encode("utf-8"))
        else:
            require(base.read(HERE / name) == text.encode("utf-8"), f"{name} differs")
    if args.report:
        args.report.write_text(json.dumps(decls, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
