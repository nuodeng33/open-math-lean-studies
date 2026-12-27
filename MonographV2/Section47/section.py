"""Prepare the auxiliary top cohomology calculations for a joint Lean 4.37.1 check."""
from __future__ import annotations
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "Chapter03Checks"))
import check as cc

ch = cc.chapter
require = ch.require
HOMES = {"plane": HERE.parent / "PlaneChecks/Lean",
         "C4": HERE.parent / "Chapter04/Lean", "extra": HERE / "Lean",
         "proj": ROOT / "StructureCompetition/Lean", "legacy": ROOT / "Monograph/Legacy4371"}


def inputs():
    plan = ch.loads(HERE / "Modules.json")
    manifest = ch.loads(HERE.parent / "Chapter03/Evidence/manifest.json")
    pins = manifest["pins"]
    require(manifest["lean"] == ch.LEAN and pins["mathlib"] == ch.MATHLIB, "revision")
    graph, src, flags, external = {}, {}, {}, set()
    for n, (origin, h) in plan["modules"].items():
        path = HOMES[origin] / ch.file_for(n)
        b = ch.normalized(path)
        require(ch.digest(b) == h, "source " + n)
        text = b.decode("utf8")
        # A line break in the documentation of singular homology puts
        # the name of the additivity axiom at the start of a line.
        scan = text.replace("the additivity\naxiom of Eilenberg--Steenrod.",
                            "the additivity axiom of Eilenberg--Steenrod.")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                              scan), n + " unsupported proof")
        src[n] = b
        graph[n] = []
        if origin == "legacy":
            flags[n] = cc.legacy_flags(ROOT, n, {"root": origin, "compiled_source": h})
        else:
            flags[n] = cc.FLAGS
        if n == "TauCeti.RingTheory.Localization.IntegerMultiple":
            flags[n] = [*flags[n], "--tstack=65536"]
        for dep in dict.fromkeys(ch.IMPORT.findall(text)):
            if dep.partition(".")[0] in ch.EXTERNAL:
                require(all(x.isidentifier() for x in dep.split(".")), "external import")
                external.add(dep)
            else:
                require(dep in plan["modules"], "missing import " + n + " -> " + dep)
                graph[n].append(dep)
    seen = set()
    for m in list(TopologicalSorter(graph).static_order())[::-1]:
        if m in plan["roots"] or m in seen:
            seen.add(m)
            seen.update(graph[m])
    require(seen == set(graph) and set(plan['roots']) <= seen, "coverage")
    extra = {ch.file_for(n) for n, x in plan["modules"].items() if x[0] == "extra"}
    require({p.relative_to(HOMES["extra"]) for p in HOMES["extra"].rglob("*.lean")} == extra,
            "source folder")
    return plan, pins, src, graph, sorted(external), flags


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--imports", action="store_true")
    p.add_argument("--work", type=Path)
    p.add_argument("--bin", type=Path)
    p.add_argument("--packages", type=Path)
    p.add_argument("--jobs", type=int, choices=[1, 2], default=1)
    p.add_argument("--part", choices=["algebra", "all"], default="all")
    args = p.parse_args()
    plan, pins, source, graph, libs, flags = inputs()
    if args.part == "algebra":
        group = {}
        for n in TopologicalSorter(graph).static_order():
            if plan["modules"][n][0] == "extra" and set(graph[n]) <= group.keys():
                group[n] = graph[n]
        graph = group
        source = {n: source[n] for n in graph}
        require(graph, "empty algebra check")
        libs = sorted({d for raw in source.values() for d in ch.IMPORT.findall(raw.decode())})
    if args.imports:
        for name in libs:
            if name.startswith("Mathlib."):
                print(name)
        return
    print("Section 4.7 graph", len(graph), "imports", len(libs), flush=True)
    if not args.work:
        return
    require(all(p and p.is_absolute() for p in [args.work, args.bin, args.packages]), "absolute paths")
    active = [n for n in graph if n in plan["roots"]]
    cc.build(args, {"files": list(graph), "roots": active}, pins, source, graph, flags)


if __name__ == "__main__":
    main()
