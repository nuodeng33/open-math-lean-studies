"""Isolate the two exact convolutions while the independent proofs run."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path

import check as cc

SEPARATE = {"section": "FirstPeakOcticMidSectionDataCheck",
            "quotient": "FirstPeakOcticMidDivideDataCheck"}


def inputs(lane):
    if lane in ("short", "places"):
        return cc.inputs(lane)
    plan, pins, source, graph, libs, flags = cc.inputs("peaks")
    if lane == "peaks":
        for goal in SEPARATE.values():
            flags[goal] = [*flags[goal], "-M10240"]
        return plan, pins, source, graph, libs, flags
    if lane == "regular":
        dependent = set(SEPARATE.values())
        for n in TopologicalSorter(graph).static_order():
            if dependent.intersection(graph[n]):
                dependent.add(n)
        keep = graph.keys() - dependent
        roots = [n for n in plan["roots"] if n in keep]
    else:
        goal = SEPARATE[lane]
        roots = [goal]
        keep = {goal}
        for n in reversed(list(TopologicalSorter(graph).static_order())):
            if n in keep:
                keep.update(graph[n])
        cc.require(keep & set(SEPARATE.values()) == {goal}, "convolutions share an unchecked input")
        flags[goal] = [*flags[goal], "-M10240"]
    cc.require(keep and roots and not keep.intersection(set(SEPARATE.values()) - set(roots)), "coverage")
    plan = dict(plan, roots=roots, files={n: h for n, h in plan["files"].items() if n in keep},
                library={n: v for n, v in plan["library"].items() if n in keep})
    graph = {n: v for n, v in graph.items() if n in keep}
    source = {n: s for n, s in source.items() if n in keep}
    cc.require(all(d in graph for deps in graph.values() for d in deps), "missing parent")
    return plan, pins, source, graph, libs, flags


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", required=True, choices=["short", "places", "peaks", "regular", *SEPARATE])
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    plan, pins, sources, graph, external, settings = inputs(args.group)
    if args.imports:
        for name in external:
            if name.partition(".")[0] == "Mathlib":
                print(name)
        return
    print("Sources", len(graph), "bytes", sum(map(len, sources.values())), "imports", len(external))
    if args.work:
        cc.require(all(p and p.is_absolute() for p in [args.bin, args.packages, args.work]),
                "pass absolute paths")
        cc.build(args, plan, pins, sources, graph, settings)


if __name__ == "__main__":
    main()
