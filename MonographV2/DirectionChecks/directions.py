"""Prepare the leading-point import closure for a joint Lean 4.37.1 check."""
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
sys.path.insert(0, str(HERE.parent / "WindowsBoost"))
import extract as archived


def inputs():
    plan = ch.loads(HERE / "Plan.json")
    manifest = ch.loads(HERE.parent / "Chapter03/Evidence/manifest.json")
    pins = manifest["pins"]
    require(manifest["lean"] == ch.LEAN and pins["mathlib"] == ch.MATHLIB, "revision")
    original = archived.plan(ROOT, "226,238,252", "exact")
    require(original["packages"] == pins, "finite library versions")
    restored = dict(archived.modules(ROOT, original))
    graph, src, flags, external = {}, {}, {}, set()
    for n, (origin, h) in plan["modules"].items():
        p = ch.file_for(n)
        flags[n] = cc.FLAGS
        if origin == "chapter":
            row = manifest["modules"][n]
            b = ch.source(ROOT, n, row)
            flags[n] = cc.legacy_flags(ROOT, n, row)
        elif origin == "recovered":
            b = restored[n]
        elif origin == "finiteJob":
            b = ch.normalized(HERE.parent / "FiniteJobs/Lean" / p)
        else:
            require(origin == "source", "source class")
            b = (HERE / "Lean" / p).read_bytes()
        require(ch.digest(b) == h, "source " + n)
        text = b.decode("utf8")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                              text), n + " unsupported proof")
        if n.partition(".")[0] in {"S193", "NW193T", "CF234", "CF236", "CF249", "CF275",
                                    "NW226", "NW238", "NW252"}:
            flags[n] = [*flags[n], "-DElab.async=false", "-M11264"]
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
    require(seen == set(graph) and len(seen) == 1089, "coverage")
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
    p.add_argument("--part", choices=["core", "axis", "finite", "wide", "joint"], default="joint")
    args = p.parse_args()
    plan, pins, source, graph, libs, flags = inputs()
    if args.imports:
        for name in libs:
            if name.startswith("Mathlib."):
                print(name)
        return
    finite = {"CF234", "CF236", "CF249", "CF275"}
    wide = {"NW226", "NW238", "NW252"}
    disabled = {"core": finite | wide, "axis": finite | wide, "finite": wide | {"S193"},
                "wide": finite | {"S193"}, "joint": set()}
    group = {}
    for n in TopologicalSorter(graph).static_order():
        if n.partition(".")[0] in disabled[args.part]:
            continue
        if args.part == "core" and n == "S193.Short3500Rz1P0Step0057":
            continue
        if all(m in group for m in graph[n]):
            group[n] = graph[n]
    if args.part in ("finite", "wide"):
        family = finite if args.part == "finite" else wide
        want = {n for n in group if n.partition(".")[0] in family}
        for n in reversed(list(group)):
            if n in want:
                want.update(group[n])
        group = {n: links for n, links in group.items() if n in want}
    graph = group
    source = {n: source[n] for n in graph}
    require(graph and (args.part != "joint" or len(graph) == len(plan["modules"])), "stage coverage")
    print("Direction graph", len(graph), "imports", len(libs), flush=True)
    if not args.work:
        return
    require(all(p and p.is_absolute() for p in [args.work, args.bin, args.packages]), "absolute paths")
    active = [n for n in graph if n in plan["roots"]]
    cc.build(args, {"files": list(graph), "roots": active}, pins, source, graph, flags)


if __name__ == "__main__":
    main()
