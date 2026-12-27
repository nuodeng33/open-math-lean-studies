"""Recover the tied parent only from its three verified bundles and exact join source."""
import argparse
from pathlib import Path
from types import SimpleNamespace
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path.insert(0, str(MONO / "TiedConclusion"))
import join as jt

need, cc, ch = jt.require, jt.cc, jt.ch


def materialize(base, binary, packages):
    data = jt.inputs()
    pins, table = data[0], data[6]
    target = base / "tied-join/Build"
    target.mkdir(parents=True, exist_ok=False)
    env, identity = cc.environment(binary, packages, target, pins)
    need(identity["compiler"] == jt.LEAN and identity["lean"] == data[7], "compiler identity")
    need(cc.file_hash(binary / "leanchecker") == jt.CHECKER, "kernel checker")
    root = "TiedBig.All"
    for name, entry in table.items():
        if name == root:
            continue
        rel = ch.file_for(name)
        saved = False
        for part in ("cf", "wide", "split"):
            parent = base / ("tied-" + part) / "Build" / rel
            if not parent.is_file():
                continue
            need(cc.file_hash(parent) == entry["source"], name + " input")
            jt.verify_file(parent, entry["parts"], name)
            if not saved:
                jt.transfer(parent, target / rel, entry["parts"])
                saved = True
        need(saved, name + " missing")
    rel = ch.file_for(root)
    src = MONO / "TiedBigJobs/Lean" / rel
    need(cc.file_hash(src) == table[root]["source"], "join source")
    (target / rel).write_bytes(src.read_bytes())
    cmd = [binary / "lean", *cc.FLAGS, "-DElab.async=false", "-o", rel.with_suffix(".olean"), rel]
    jt.checked(cmd, target, env, "rebuild tied parent")
    for name, entry in table.items():
        f = target / ch.file_for(name)
        need(cc.file_hash(f) == entry["source"], name)
        jt.verify_file(f, entry["parts"], name)
    print("Exact parent recovered", len(table), flush=True)

    # Restore a missing acceleration cache from the pinned sources.
    for which in ("tied-input", "plane-work"):
        work = base / which
        if (work / "Objects").is_dir():
            continue
        if which == "tied-input":
            _, src, graph, settings = data[0], data[1], data[2], data[4]
            graph = {n: graph[n] for n in data[-2]}
            src = {n: src[n] for n in graph}
            goals = [jt.REDUCTION]
        else:
            sys.path.insert(0, str(MONO / "PlaneChecks"))
            import planes
            plan, pp, src, graph, _, settings = planes.inputs()
            need(pp == pins, "plane library versions")
            goals = plan["roots"]
        args = SimpleNamespace(work=work, bin=binary, packages=packages, jobs=2)
        cc.build(args, dict(files=[], roots=goals), pins, src, graph, settings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("base", "bin", "packages"):
        parser.add_argument("--" + arg, type=Path, required=True)
    a = parser.parse_args()
    need(all(p.is_absolute() for p in (a.base, a.bin, a.packages)), "absolute paths")
    need(not a.base.resolve().is_relative_to(MONO.parent), "separate work directory")
    materialize(a.base, a.bin, a.packages)
