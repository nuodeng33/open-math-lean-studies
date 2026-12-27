"""Rebuild exact preparation inputs and test the first degree-56 axis certificate."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import importlib.util
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path.insert(0, str(MONO / "Chapter03Checks"))
import check as cc

ch = cc.chapter
need, sha = ch.require, ch.digest
spec = importlib.util.spec_from_file_location("monograph_upper", MONO / "replay.py")
upper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(upper)
AXES = {"AllAxes56.Core": "dc34d24453ced91a685b763a5169ee2d6da0e683d40da7759fc8752d49548681",
        "AllAxes56.J06P": "e53b6d66c23031ef5d9a19fda87d5e4f46d3efec229a8fd4d2a23559cc83446b"}
BOX = [*cc.FLAGS, "-DElab.async=false", "-M11264"]


def inputs(part):
    archive = ch.loads(MONO / "Evidence/Upper/manifest.json")
    need(archive["lean"] == ch.LEAN and archive["mathlib"] == ch.MATHLIB, "compiler versions")
    pins = archive["pins"]
    graph, settings, external = {}, {}, set()
    if part in ("rolling", "printed"):
        root = MONO / "Chapter05/Rolling"
        plan = ch.loads(root / "manifest.json")
        need(plan["lean_commit"] == ch.LEAN and plan["mathlib_commit"] == ch.MATHLIB, "rolling pins")
        src = {}
        for n, item in plan["modules"].items():
            need(item["flags"] == cc.FLAGS[:-2], n + " strict flags")
            path = root / "src" / ch.file_for(n)
            need(path.relative_to(root).as_posix() == item["source"], n + " path")
            src[n] = path.read_bytes()
            need(sha(src[n]) == item["source_sha256"], n + " archived source")
            settings[n] = cc.FLAGS
        need(len(src) == 671, "rolling graph")
        for n in src:
            if n.startswith("MatrixCertificates."):
                settings[n] = cc.legacy_flags(MONO.parent, n, dict(root="legacy", compiled_source=sha(src[n])))
        need(sum(n.startswith("MatrixCertificates.") for n in src) == 89, "matrix inputs")
        if part == "printed":
            index = HERE / "Hundred.json"
            need(cc.file_hash(index) == "b13606ce16bf97208df8a875904c25220ac6c761feac3b5f3638e6756244f1d8", "printed plan")
            delta = ch.loads(index)
            base = delta["base"]
            need(len(base) == 626 and set(base) <= src.keys(), "shared inputs")
            for n, digest in delta["extensions"].items():
                if n not in src:
                    src[n] = (HERE / "Hundred" / ch.file_for(n)).read_bytes()
                    settings[n] = cc.FLAGS
                need(sha(src[n]) == digest, "printed diagram " + n)
            need(len(src) == 691, "combined graphs")
    else:
        need(part == "axis", "input selection")
        names, src = upper.closure(["Ch6Upper.CubicLineCharts"])
        need(len(names) == 74, "axis parents")
        for n in names:
            need(sha(src[n]) == archive["sources"][n], "chapter input " + n)
            if n.startswith("MatrixCertificates."):
                settings[n] = cc.legacy_flags(MONO.parent, n, dict(root="legacy", compiled_source=sha(src[n])))
            else:
                settings[n] = cc.FLAGS
        for n, h in AXES.items():
            src[n] = (HERE / "Lean" / ch.file_for(n)).read_bytes()
            need(sha(src[n]) == h, n)
            settings[n] = BOX if n != "AllAxes56.Core" else cc.FLAGS

    for n, raw in src.items():
        text = raw.decode()
        need(not re.search(r"(?m)^\s*(?:sorry|admit|axiom|unsafe)\b|\b(?:sorryAx|native_decide)\b",
                           text), "unsupported proof " + n)
        links = []
        for k in dict.fromkeys(ch.IMPORT.findall(text)):
            if k.partition(".")[0] in ch.EXTERNAL:
                need(all(s.isidentifier() for s in k.split(".")), "external name")
                external.add(k)
            else:
                need(k in src, "import " + n + " -> " + k)
                links.append(k)
        graph[n] = links
        if part in ("rolling", "printed") and n in plan["modules"]:
            old = plan["modules"][n]["local_import_sha256"]
            need({k: sha(src[k]) for k in links} == old, n + " imports")
    order = list(TopologicalSorter(graph).static_order())
    if part == "printed":
        required = {"HundredSameTrace", "HundredMerge"}
        for n in reversed(order):
            if n in required:
                required.update(graph[n])
        need(required == set(base) | set(delta["extensions"]) and len(required) == 652,
             "printed import closure")
    roots = sorted(set(order) - {n for links in graph.values() for n in links})
    if part == "axis":
        need(roots == ["AllAxes56.J06P"], "axis root")
    return dict(files=order, roots=roots), pins, src, graph, sorted(external), settings


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part", choices=["rolling", "printed", "axis"], required=True)
    p.add_argument("--imports", action="store_true")
    for arg in ("work", "bin", "packages"):
        p.add_argument("--" + arg, type=Path)
    p.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    a = p.parse_args()
    plan, pins, src, graph, libs, settings = inputs(a.part)
    if a.imports:
        print(*[n for n in libs if n.startswith("Mathlib.")], sep="\n")
    elif a.work:
        need(all(f.is_absolute() for f in (a.work, a.bin, a.packages)), "absolute paths")
        cc.build(a, plan, pins, src, graph, settings)
    else:
        print(a.part, len(plan["roots"]), "roots", len(src), "modules", len(libs), "imports")


if __name__ == "__main__":
    main()
