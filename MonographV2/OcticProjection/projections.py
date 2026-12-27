"""Check the nine projection arguments via their exact integer product tables."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "PoleChecks"))
import poles

cc = poles.cc
need = cc.require
ch = cc.chapter
PIN = "a436b0bd1531d832c4468d2c3dca6cbb52adedfcacaee887b47976232123f483"


def closure(graph, roots):
    needed = set(roots)
    for n in reversed(list(TopologicalSorter(graph).static_order())):
        if n in needed:
            needed.update(graph[n])
    return needed


def inputs(part):
    path = HERE / "Plan.json"
    need(cc.file_hash(path) == PIN, "changed input")
    plan = ch.loads(path)
    _, pins, sources, graph, libs, flags = poles.inputs()
    names = set(plan["files"])
    need({p.relative_to(HERE / "Lean") for p in (HERE / "Lean").rglob("*.lean")} ==
         {ch.file_for(n) for n in names}, "source inventory")
    need({n for n in plan["prerequisites"]} ==
         {n for n in ["FirstPeakOcticMidOps", "FirstPeakOcticMidCert", "FirstPeakOcticMidSection"]}, "shared inputs")
    for n, info in plan["files"].items():
        need(re.fullmatch("FirstPeakOcticMid(?:Dense[A-Za-z0-9]*|(?:Primary|Refined)[0-9]+)", n) and info["name"] == n, "module")
        raw = (HERE / "Lean" / ch.file_for(n)).read_bytes()
        need(ch.digest(raw) == info["sha256"] and len(raw) == info["bytes"], n + " bytes")
        text = raw.decode()
        need(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                           text), n + " unsupported proof")
        parents = ch.IMPORT.findall(text)
        need(parents == info["imports"] and set(parents) <= names | set(plan["prerequisites"]),
             n + " parents")
        sources[n], graph[n] = raw, parents
        flags[n] = [*cc.FLAGS, "-DElab.async=false", "-M11264"]
    roots = plan["roots"]
    need(len(roots) == len(set(roots)) == 9 and closure(graph, roots).intersection(names) == names,
         "complete table coverage")
    low = [n for n in roots if n.endswith(("5", "6", "7"))]
    groups = {"low": low, "high": [n for n in roots if n not in low], "all": roots}
    selected = groups[part]
    use = closure(graph, selected)
    return dict(roots=selected, files=sorted(names & use)), pins, {n: sources[n] for n in use}, \
        {n: graph[n] for n in sorted(use)}, libs, flags


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=["low", "high", "all"], default="all")
    parser.add_argument("--imports", action="store_true")
    for name in ("work", "bin", "packages"):
        parser.add_argument("--" + name, type=Path)
    args = parser.parse_args()
    args.jobs = 1
    plan, pins, sources, graph, libs, flags = inputs(args.part)
    if args.imports:
        print(*[m for m in libs if m.startswith("Mathlib.")], sep="\n")
        return
    print("Projection tables", args.part, len(plan["files"]), "in", len(graph), "modules", flush=True)
    if args.work:
        need(all(p and p.is_absolute() for p in (args.work, args.bin, args.packages)), "paths")
        cc.build(args, plan, pins, sources, graph, flags)


if __name__ == "__main__":
    main()
