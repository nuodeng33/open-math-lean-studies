"""Stock kernel replay of the relative top cohomology calculation."""
from __future__ import annotations
import argparse
from graphlib import TopologicalSorter
import os
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / k) for k in ("Chapter03Checks", "LargeJobs", "PlaneKernel", "Section47")]
import check as cc
import jobs as stock
import plane_replay as kernel

import section
ch, need, sha, canon, FLAGS = cc.chapter, kernel.require, cc.chapter.digest, cc.canon, cc.FLAGS
LEAN, VERSION = kernel.LEAN, kernel.VERSION
FINAL = "OriginalBound481"
PIN = "c724910ff11eef4b007180cc42e280d5628008a6b16677c52a99aa7bf730b33b"
ORIGIN = "5c4a744655fa78cb67fd410a50650a9af1f73f0f"
STAGES = ("One", "Two", "Three", "Four")
NAMES = ["ActualCover481", "Realize481", "OriginalComparison481", "ActualBasis481", "SignChange481",
         "ActualSeam481", "OriginalBound481"]
GOALS = ["MultiplicationBudget.DropUnion.Twisted481." + k for k in (
    "basePlane_surjective", "basePlane_isCoveringMap", "basePlane_exactly_two", "actual_levels481",
    "actual_base_vanishing", "actual_group_comparison", "actual_quotient_surjective",
    "bound_from_selected", "signedPoint_change", "actual_seam481", "actual_top_obstruction_group",
    "original_bound")]


def endpoint():
    return stock.inspection(NAMES, GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")


def fingerprint(data, files):
    _, pins, src, graph, _, flags = data
    order = list(TopologicalSorter(graph).static_order())
    need(len(order) == 1079 and order[-1] == FINAL and set(files) == set(order), "inventory")
    refs = {}
    identity = dict(lean=VERSION, compiler=LEAN, pins=pins, flags=FLAGS)
    envhash = ch.digest(canon(identity))
    for name in order:
        result = files[name]
        need(".olean" in result and set(result) <= {".olean", ".olean.server", ".olean.private",
                ".ir", ".ir.sig"} and all(re.fullmatch("[a-f0-9]{64}", x) for x in result.values()),
                name + " products")
        goal = dict(input=ch.digest(src[name]), environment=envhash,
                    imports={d: refs[d] for d in graph[name]})
        if flags[name] != FLAGS:
            goal["legacy_flags"] = flags[name]
        refs[name] = ch.digest(canon([goal, result]))
    need(refs[FINAL] == PIN, "source, compilation inputs or output changed")
    return order, identity


def probe(names):
    return stock.inspection(names, []).removeprefix(b"module\n").replace(b"import all ", b"import ")


def parse_audit(text, names):
    rows = {}
    for line in text.splitlines():
        match = re.fullmatch(r"AUDIT (\S+) (\d+) (\d+) ?([A-P]*)", line)
        need(match and match[1] not in rows, "declaration audit line")
        n, count, theorems, bitmap = match.groups()
        need(len(bitmap) == int(count) and sum(c >= "I" for c in bitmap) == int(theorems),
             "declaration census " + n)
        rows[n] = [int(count), int(theorems)]
    need(set(names) == set(rows), "missing declaration audit")
    return rows


def batches(order, part):
    return [(i, targets, names) for i, (targets, names) in enumerate(kernel.groups(order))
            if i % len(STAGES) == STAGES.index(part)]


def verify(data, part, r):
    need(set(r) == {"base", "part", "checker", "identity", "products", "inspections", "kernel",
                    "endpoint", "probe"}, "receipt fields")
    need(r["base"] == ORIGIN and r["part"] == part and r["checker"] == kernel.CHECKER, "checker and source")
    order, identity = fingerprint(data, r["products"])
    need(identity == r["identity"], "compiler")
    todo = batches(order, part)
    need(len(todo) == len(r["inspections"]) == len(r["kernel"]), "batch count")
    rows = {}
    for (i, targets, names), entry, run in zip(todo, r["inspections"], r["kernel"]):
        need(set(entry) == {"input", "run"} and entry["input"] == sha(probe(names)), "inspection input")
        log = kernel.check_run(entry["run"], ["lean", *FLAGS, f"Inspect{i:03d}.lean"])
        rows.update(parse_audit(log, names))
        result = kernel.check_run(run, ["leanchecker", "-v", *targets])
        stock.check_kernel(result, names)
    need(r["probe"] == sha(endpoint()), "endpoint inspection")
    audit = kernel.check_run(r["endpoint"], ["lean", *FLAGS, "InspectTop.lean"])
    counts, goals = stock.read_audit(audit.strip(), NAMES, GOALS)
    need(all(row == counts[n] for n, row in rows.items() if n in counts), "endpoint counts")
    need(all(counts[n][1] > 0 for n in NAMES), "missing proof")
    return dict(part=part, modules=len(rows), batches=len(todo), declarations=sum(x[0] for x in rows.values()),
                theorems=sum(x[1] for x in rows.values()), endpoint_counts=counts, goals=goals)


def run(data, args):
    logs = args.work / "Checked"
    obj = args.work / "Objects"
    logs.mkdir(exist_ok=False)
    src = data[2]
    env, identity = cc.environment(args.bin, args.packages, obj, data[1])
    files = {n: cc.products(obj / ch.file_for(n)) for n in src}
    order, expected = fingerprint(data, files)
    need(identity == expected and cc.file_hash(args.bin / "leanchecker") == kernel.CHECKER, "binaries")

    def unchanged():
        need({p.relative_to(obj) for p in obj.rglob("*.olean")} ==
             {ch.file_for(n).with_suffix(".olean") for n in src}, "object tree")
        for n, b in src.items():
            p = obj / ch.file_for(n)
            need(p.read_bytes() == b and cc.products(p) == files[n], n + " modified")

    def execute(cmd):
        start = time.monotonic()
        proc = subprocess.run([args.bin / cmd[0], *cmd[1:]], env=env, cwd=obj, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
        line = dict(command=cmd, text=proc.stdout.decode(), exit=proc.returncode,
                    seconds=round(time.monotonic() - start, 3))
        print(cmd[0], cmd[-1], proc.returncode, line["seconds"], flush=True)
        if proc.returncode:
            print(line["text"][-1800:], flush=True)
        kernel.check_run(line, cmd)
        return line

    def inspect(file, src):
        f = obj / file
        need(not f.exists(), "in use " + file)
        f.write_bytes(src)
        result = execute(["lean", *FLAGS, file])
        need(f.read_bytes() == src, "changed probe")
        return result

    unchanged()
    root = inspect("InspectTop.lean", endpoint())
    print(stock.read_audit(root["text"].strip(), NAMES, GOALS)[0], flush=True)
    checks, records = [], []
    for i, targets, names in batches(order, args.part):
        source = probe(names)
        audit = inspect(f"Inspect{i:03d}.lean", source)
        parse_audit(audit["text"], names)
        checks.append(dict(input=sha(source), run=audit))
        record = execute(["leanchecker", "-v", *targets])
        stock.check_kernel(record["text"], names)
        records.append(record)
        cc.save(logs / "Kernel.json", canon(records))
    unchanged()
    raw = stock.encode(dict(base=ORIGIN, part=args.part, checker=kernel.CHECKER, identity=identity,
                            products=files, inspections=checks, kernel=records,
                            endpoint=root, probe=sha(endpoint())))
    done = verify(data, args.part, stock.unpack(raw))
    done["sha256"] = sha(raw)
    cc.save(logs / "Receipt.b64", raw)
    cc.save(logs / "Accepted.json", canon(done))
    print("VERIFIED", done, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part", choices=STAGES)
    p.add_argument("--imports", action="store_true")
    for name in ("work", "bin", "packages", "verify"):
        p.add_argument("--" + name, type=Path)
    p.add_argument("--sha")
    a = p.parse_args()
    data = section.inputs()
    if a.imports:
        print(*[n for n in data[4] if n.startswith("Mathlib.")], sep="\n")
    elif a.verify:
        b = a.verify.read_bytes()
        need(a.part and sha(b) == a.sha, "record digest")
        print(verify(data, a.part, stock.unpack(b)))
    elif a.work:
        need(a.part and all(t.is_absolute() for t in (a.work, a.bin, a.packages)) and
             not a.work.resolve().is_relative_to(MONO.parent), "work directory")
        run(data, a)
    else:
        order = list(TopologicalSorter(data[3]).static_order())
        checked = [n for part in STAGES for _, _, names in batches(order, part) for n in names]
        need(sorted(checked) == sorted(order) and len(order) == 1079 and order[-1] == FINAL, "scope")
        print("Top group graph", len(checked), "modules", len(GOALS), "goals")


if __name__ == "__main__":
    main()
