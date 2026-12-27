"""Check the degree-drop and low-degree inputs for the degree-56 line argument."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path.insert(0, str(MONO / "RealInputs"))
import parents as chart
import background

cc, ch = chart.cc, chart.ch
need, sha = ch.require, ch.digest
ADDED = {"AllAxes56.Reduce": "4e2ded7b897fe372fb3324e9b66d81aa6344d1384b13154b55e084a6314d0725",
         "AllAxes56.Listed": "5b1bf71cd31a44afa82dfa599093e4486520f4e85aa25ea3be437a15493a4f39",
         "AllAxes56.Transfer": "071d026620870ffb9f67754a95a0cf149fefd1e8c0dd34ca38a803854aac3634"}
CORE = "AllAxes56.Core"
PIN = "c2c127af19ab7079b7a821681ed0382c0e269ce6cf117f41fc98dbbfab7a26f2"


def inputs():
    _, pins, old, _, _, settings = chart.inputs("axis")
    src = background.parents(MONO.parent)
    for n in set(old) - {CORE, "AllAxes56.J06P"}:
        need(old[n] == src[n], n + " shared source")
    src[CORE] = old[CORE]
    for n, digest in ADDED.items():
        b = (HERE / "Lean" / ch.file_for(n)).read_bytes()
        need(sha(b) == digest, "assembly source " + n)
        src[n] = b
    graph, external, flags = {}, set(), {}
    for n, b in src.items():
        text = b.decode()
        need(not re.search(r"(?m)^\s*(?:axiom|unsafe|admit|sorry)\b|\b(?:native_decide|sorryAx)\b",
                           text), "unsupported proof " + n)
        flags[n] = settings.get(n, cc.FLAGS)
        graph[n] = []
        for d in dict.fromkeys(ch.IMPORT.findall(text)):
            if d.partition(".")[0] in ch.EXTERNAL:
                need(all(k.isidentifier() for k in d.split(".")), d)
                external.add(d)
            else:
                need(d in src, n + " -> " + d)
                graph[n].append(d)
    order = list(TopologicalSorter(graph).static_order())
    roots = sorted(set(order) - {x for k in order for x in graph[k]})
    need(len(order) == 455 and roots == ["AllAxes56.Listed", "AllAxes56.Transfer"], "reduction scope")
    return dict(files=order, roots=roots), pins, src, graph, sorted(external), flags


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("work", "packages", "bin"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    args = parser.parse_args()
    plan, pins, src, graph, libs, flags = inputs()
    if args.imports:
        print(*[s for s in libs if s.startswith("Mathlib.")], sep="\n")
    elif args.work:
        need(all(t.is_absolute() for t in (args.work, args.bin, args.packages)), "paths")
        cc.build(args, plan, pins, src, graph, flags)
        summary = ch.loads(args.work / "Report/Summary.json")
        need(summary["results"][CORE] == PIN, "shared chart and certificate")
    else:
        print("Boundary inputs", len(src), plan["roots"])


if __name__ == "__main__":
    main()
