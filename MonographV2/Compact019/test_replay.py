"""Local source and rejection tests. These tests do not run Lean."""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import replay as r


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("invalid case accepted")


def main(repo):
    j, _, graph0, first = r.load(repo, "pilot")
    _, plan, graph, files = r.load(repo, "all")
    r.require(list(graph)[:108] == list(graph0) and
              all(files[m] == raw and graph[m] == graph0[m] for m,raw in first.items()), "initial batch")
    r.require(set(TopologicalSorter(graph).static_order()) == set(files), "acyclic")
    r.require(sum(len(f) for f in files.values()) == plan["bytes"] == 259381368, "source size")
    r.require(len(plan["pilot"]) == 25 and len(set(plan["pilot"])) == 25, "initial outputs")
    r.require(all(m in graph0 for m in plan["pilot"]), "pilot coverage")
    r.require("FirstSliceBulk019M00306" in graph[plan["anchor"]], "prefix")
    r.require(len([m for m in graph if m.startswith("FirstSliceEnd019M")]) == 797, "blocks")
    r.require("FirstSliceTightDigit019" in graph and
              "FirstSliceTightDigit019" not in graph0, "digit decoder")
    r.require(len(graph) == plan["count"] == 1160, "packed source count")
    probes, runs = r.inventory(j, plan, list(files))
    a, k = r.inventory(j, plan, list(first))
    r.require(all(probes[x] == y for x,y in a.items()) and all(runs[x] == y for x,y in k.items()), "resume boundaries")
    r.require(Counter(m for b in probes.values() for m in b[0]) == Counter(list(files)), "inspection coverage")
    r.require(Counter(m for b in runs.values() for m in b) == Counter(list(files)), "kernel coverage")
    stock = ["NW019T.Prepare", "NW019T.Final"]
    r.require(runs["Stock"] == stock and "Stock" not in k, "stock command")
    count = 0
    for root in ("NW019S.Prepare", "NW019T.Prepare"):
        buf = files[root]
        for pos in [0, 5, 10]:
            parts = buf.split(b"def orig : List ")[1].split(b"[",1)[1].split(b"]")[0].split(b",")
            edited = buf.replace(parts[pos].strip(), b"0x0", 1)
            r.require(edited != buf, "test alteration")
            reject(r.original, j, repo, {**files, root: edited}, True)
            count += 1
    for m, old in [("NW019T.Final", b"ReviewCut.inputs_equal"),
                   ("NW019T.Final", b"Fin 10"), ("NW019T.Final", b"2502"),
                   ("FirstSlicePrefixAnchor019", b"p3500")]:
        edited = files[m].replace(old, b"bad")
        r.require(edited != files[m], "endpoint alteration")
        reject(r.original, j, repo, {**files, m: edited}, True)
        count += 1
    reject(j.check_kernel, "replaying NW019T.Final\n", stock)
    reject(j.check_kernel, "", stock)
    reject(j.check_kernel, "replaying NW019T.Prepare\n" * 2, stock)
    reject(j.clean, "warning: stale inputs", "negative")
    reject(j.clean, "sorryAx", "negative")
    reject(r.identity, j, plan, "Lean (version 4.37.1)")
    print("Source checks passed,", len(probes), "audits and", len(runs),
          "replay batches planned,", count + 6, "invalid inputs rejected")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=r.ROOT.parent.parent)
    main(p.parse_args().repo.resolve())
