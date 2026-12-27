"""Prepare the two-pencil import closure for a joint Lean 4.37.1 check."""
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


def inputs():
    plan = ch.loads(HERE / "Plan.json")
    manifest = ch.loads(HERE.parent / "Chapter03/Evidence/manifest.json")
    pins = manifest["pins"]
    require(manifest["lean"] == ch.LEAN and pins["mathlib"] == ch.MATHLIB, "revision")
    graph, src, flags, external = {}, {}, {}, set()
    for n, (origin, h) in plan["modules"].items():
        p = ch.file_for(n)
        flags[n] = cc.FLAGS
        if origin == "checked":
            row = manifest["modules"][n]
            b = ch.source(ROOT, n, row)
            flags[n] = cc.legacy_flags(ROOT, n, row)
        else:
            require(origin == "source", "source class")
            b = (HERE / "Lean" / p).read_bytes()
        require(ch.digest(b) == h, "source " + n)
        if n in ("FirstPeakOcticMidSectionDataCheck", "FirstPeakOcticMidDivideDataCheck"):
            flags[n] = [*flags[n], "-M10240"]
        if re.fullmatch("FirstPeakOcticMid(Dense[A-Za-z0-9]*|(?:Primary|Refined)[0-9]+)", n):
            flags[n] = [*flags[n], "-DElab.async=false", "-M11264"]
        text = b.decode("utf8")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                              text), n + " unsupported proof")
        src[n] = b
        graph[n] = []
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
    require(seen == set(graph) and len(seen) == 2473, "coverage")
    extra = {ch.file_for(n) for n, x in plan["modules"].items() if x[0] == "source"}
    require({p.relative_to((HERE / "Lean")) for p in (HERE / "Lean").rglob("*.lean")} == extra,
            "source folder")
    return plan, pins, src, graph, sorted(external), flags


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--imports", action="store_true")
    p.add_argument("--work", type=Path)
    p.add_argument("--bin", type=Path)
    p.add_argument("--packages", type=Path)
    p.add_argument("--jobs", type=int, choices=[1, 2], default=1)
    p.add_argument("--foundation", action="store_true")
    p.add_argument("--before-projections", action="store_true")
    args = p.parse_args()
    plan, pins, source, graph, libs, flags = inputs()
    if args.imports:
        for name in libs:
            if name.startswith("Mathlib."):
                print(name)
        return
    if args.before_projections:
        deferred = {n for n in graph if re.fullmatch(r"FirstPeakOcticMid(Primary|Refined)\d+", n)}
        require(len(deferred) == 9, "projection set")
        for n in TopologicalSorter(graph).static_order():
            if deferred.intersection(graph[n]):
                deferred.add(n)
        graph = {n: links for n, links in graph.items() if n not in deferred}
        source = {n: source[n] for n in graph}
        require("SecondPoleLinkPeakDirectionParity" in graph, "second pencil")
    if args.foundation:
        group = {}
        for n in TopologicalSorter(graph).static_order():
            if plan["modules"][n][0] != "checked":
                continue
            if all(m in group for m in graph[n]):
                group[n] = graph[n]
        graph = group
        source = {n: source[n] for n in graph}
    print("Two-pencil graph", len(graph), "imports", len(libs), flush=True)
    if not args.work:
        return
    require(all(p and p.is_absolute() for p in [args.work, args.bin, args.packages]), "absolute paths")
    active = [n for n in graph if n in plan["roots"]]
    if args.before_projections:
        children = {d for ds in graph.values() for d in ds}
        active = sorted(set(graph) - children)
    cc.build(args, {"files": list(graph), "roots": active}, pins, source, graph, flags)


if __name__ == "__main__":
    main()
