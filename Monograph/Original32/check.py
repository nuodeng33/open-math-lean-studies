"""Rebuild external proof modules from pinned sources, then check and replay this package."""
from __future__ import annotations

from graphlib import TopologicalSorter
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
import verify_package as pkg
from verify_package import base

PARENTS = {"Extensions", "Generic32", "Wires32"}


def module_root(name):
    return ROOT


def references(source):
    return sorted({m for m in pkg.IMPORTS.findall(base.read(source).decode())
                   if m.split('.')[0] in PARENTS})


def upstream():
    files, _ = pkg.graph(HERE)
    pending = {m for src in files.values() for m in references(src)}
    graph, hashes = {}, {}
    while pending:
        mod = min(pending)
        pending.remove(mod)
        name, stem = mod.split(".")
        path = module_root(name) / name / (stem + ".lean")
        raw = base.read(path).decode()
        base.require(not base.FORBIDDEN.search(raw), f"forbidden construction: {mod}")
        expected = json.loads(base.read(path.parent / "AUDIT.json"))
        base.require(expected["trust"] == 0 and expected["lean"] == base.LEAN
                     and expected["mathlib"] == base.MATHLIB and mod in expected["replayed"]
                     and expected["research_snapshot"] == base.PIN, f"unverified dependency: {mod}")
        hashes[mod] = base.source_hash(path)
        base.require(expected["sha256"][mod] == hashes[mod], f"changed source: {mod}")
        graph[mod] = references(path)
        pending |= set(graph[mod]) - set(graph)
    base.require({m.split('.')[0] for m in graph} == PARENTS, "external imports changed")
    archive = {}
    for parent in sorted(PARENTS | {"Legacy4371"}):
        manifest = json.loads(base.read(ROOT / parent / "AUDIT.json"))
        for path, item in manifest.get("legacy", manifest.get("original_blobs", {})).items():
            name = (path[:-5].replace("/", ".") if parent == "Legacy4371"
                    else parent + "." + Path(path).stem)
            blob = item["git_blob"] if isinstance(item, dict) else item
            base.require(name not in archive, name)
            archive[name] = (path, blob)
    expected = re.findall(r"^    `([\w.]+)[,\]]", base.read(HERE / "Audit.lean").decode(), re.M)
    base.require(expected == sorted(archive) and len(expected) == 157, "original module set")
    base.require(set(graph) == {n for n in expected if n.split(".")[0] in PARENTS}, "upstream coverage")
    return list(TopologicalSorter(graph).static_order()), hashes, archive


def check(work, build):
    initial = {p: base.source_hash(p) for p in (Path(__file__), Path(pkg.__file__))}
    order, hashes, archive = upstream()
    env, core = pkg.core_environment(build)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    for mod in order:
        rel = Path(*mod.split(".")).with_suffix(".lean")
        (work / rel).parent.mkdir(exist_ok=True)
        shutil.copyfile(module_root(rel.parts[0]) / rel, work / rel)
        print("Checking", mod, flush=True)
        out = base.run(work, ["lean", "--trust=0", "-DwarningAsError=true",
                        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "-o", str(rel.with_suffix(".olean")), str(rel)], env=env)
        base.require(not out.strip(), f"unexpected diagnostic in {mod}: {out[:500]}")
    for mod in order:
        print("Replaying", mod, flush=True)
        cmd = ["leanchecker", "-v", mod]
        if lock := os.environ.get("MF25_REPLAY_LOCK"):
            cmd = ["flock", lock, *cmd]
        out = base.run(work, cmd, env=env)
        base.require(re.findall(r"^replaying (\S+)$", out, re.M) == [mod], f"replay failed: {mod}")
    docs, rows = pkg.verify(HERE, work, build)
    base.require((order, hashes, archive) == upstream(), "dependency drift")
    for mod in order:
        src = work / Path(*mod.split(".")).with_suffix(".lean")
        base.require(base.source_hash(src) == hashes[mod], f"private source changed: {mod}")
    base.require(all(h == base.source_hash(p) for p, h in initial.items()), "checker drift")
    report = json.loads(docs["AUDIT.json"])
    base.require(report["core_source_sha256"] == core, "core drift")
    report.update(check_script_sha256=initial[Path(__file__)],
                  package_checker_sha256=initial[Path(pkg.__file__)],
                  upstream_sha256=hashes, upstream_replayed=sorted(order))
    docs["AUDIT.json"] = json.dumps(report, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    lines = ["module\toriginal\tgit_blob"]
    lines += ["\t".join((name, *archive[name])) for name in sorted(archive)]
    docs["ORIGINALS.tsv"] = "\n".join(lines) + "\n"
    return docs, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-build", type=Path, required=True,
                        help="retained build verified by Legacy4371/verify.py")
    parser.add_argument("--build-dir", type=Path, help="new or empty folder for package objects")
    parser.add_argument("--record", action="store_true", help="update the verification snapshots")
    parser.add_argument("--report", type=Path, help="save all constant dependencies")
    parser.add_argument("--replay-lock", type=Path, help="acquire this flock per replay")
    args = parser.parse_args()
    if args.replay_lock:
        os.environ["MF25_REPLAY_LOCK"] = str(args.replay_lock.resolve())
    with tempfile.TemporaryDirectory(prefix=HERE.name + "-") as tmp:
        work = args.build_dir.resolve() if args.build_dir else Path(tmp).resolve()
        work.mkdir(exist_ok=True, parents=True)
        base.require(not any(work.iterdir()), "proof directory is not empty")
        docs, rows = check(work, args.core_build.resolve(strict=True))
    for name, data in docs.items():
        if args.record:
            (HERE / name).write_bytes(data.encode())
        else:
            base.require(base.read(HERE / name) == data.encode(), f"{name} mismatch")
    if args.report:
        args.report.write_text(json.dumps(rows, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
