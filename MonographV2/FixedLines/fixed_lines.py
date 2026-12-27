"""Stock kernel replay of the degree-56 line theorem for arbitrary fixed lower coefficients."""
from __future__ import annotations
import argparse
from graphlib import TopologicalSorter
import os
import importlib.util
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / k) for k in ("Chapter03Checks", "LargeJobs", "PlaneKernel", "AxisCases", "Boundary56")]
import check as cc
import jobs as stock
import plane_replay as kernel

import boxes
import reduce
spec = importlib.util.spec_from_file_location("verified_axes", MONO / "AxisCaseReceipts/replay.py")
cert = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cert)
ch, need, sha, canon, FLAGS = cc.chapter, kernel.require, cc.chapter.digest, cc.canon, cc.FLAGS
LEAN, VERSION = kernel.LEAN, kernel.VERSION
FINAL = "AllAxes56.All"
TABLE = "AllAxes56.Table"
ORIGIN = "eb45a28859349115058c65f6b75fcf004cab0bfa"
LOWER = "619b7f4c01ef4bcd72a87531c528c22191fe444b9cdd060e658426b6632ea2cd"
STAGES = ("Lines",)
EXTRAS = {TABLE: "8690a0137a533a411a35c17b2a3008d71749ba48875ee30035ba0eb191fea808",
          FINAL: "642320ccb21558938b123b0c07917f38e278c2fd5658219dd24bcd1c3c4bed86"}
NAMES = ["AllAxes56.Reduce", "AllAxes56.Listed", "AllAxes56.Transfer", TABLE, FINAL]
GOALS = ["AllAxes56." + k for k in (
    "middle", "listed_table", "both_signs", "strict_distance", "all_axes", "middle_both_signs",
    "boundary_both_signs", "boundary_exact", "leading_strict")]


@cache
def common():
    data = boxes.inputs()
    files, totals = cert.validate(data, cert.read())
    need(len(files) == totals["modules"] == 149 and totals["cases"] == 74, "signed certificates")
    return data, files


def inputs():
    _, pins, src, graph, libs, flags = reduce.inputs()
    (keys, sources, links, opts, lib, cases), _ = common()
    need(keys == pins and len(set(src) & set(sources)) == 75, "shared chart")
    for n in sources:
        need(src.setdefault(n, sources[n]) == sources[n] and graph.setdefault(n, links[n]) == links[n]
             and flags.setdefault(n, opts[n]) == opts[n], "dependencies " + n)
    for n, h in EXTRAS.items():
        b = (HERE / "Lean" / ch.file_for(n)).read_bytes()
        need(sha(b) == h and not re.search(rb"(?m)^\s*(?:axiom|unsafe|admit|sorry)\b|\b(?:native_decide|sorryAx)\b",
                                          b), "proof " + n)
        src[n], graph[n], flags[n] = b, list(dict.fromkeys(ch.IMPORT.findall(b.decode()))), FLAGS
        need(set(graph[n]) <= set(src), "parents " + n)
    need(sorted(graph[TABLE]) == sorted([*cases, "AllAxes56.Listed"]) and
         sorted(graph[FINAL]) == sorted([TABLE, "AllAxes56.Transfer"]), "joint theorem imports")
    order = list(TopologicalSorter(graph).static_order())
    seen = {FINAL}
    for n in reversed(order):
        if n in seen:
            seen.update(graph[n])
    need(seen == set(graph) and len(order) == 531, "full line theorem")
    return dict(files=order, roots=[FINAL]), pins, src, graph, sorted(set(libs) | set(lib)), flags


def endpoint():
    return stock.inspection(NAMES, GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")


def fingerprint(data, files, *, initial=False):
    _, pins, src, graph, _, flags = data
    order = list(TopologicalSorter(graph).static_order())
    need(len(order) == 531 and order[-1] == FINAL and TABLE in order, "scope")
    if initial:
        order = [n for n in order if n not in EXTRAS]
    need(set(files) == set(order), "inventory")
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
    axes, earlier = common()
    need(all(files[k] == h for k, h in earlier.items()), "signed chart objects")
    lower = {k: v for k, v in refs.items() if k not in EXTRAS and k not in axes[5]}
    need(len(lower) == 455 and sha(canon(lower)) == LOWER, "boundary inputs")
    return [n for n in order if n not in earlier], identity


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


def command(name):
    src = ch.file_for(name)
    return ["lean", *FLAGS, "-o", src.with_suffix(".olean").as_posix(), src.as_posix()]


def verify(data, part, r):
    need(set(r) == {"base", "part", "checker", "identity", "products", "inspections", "kernel",
                    "endpoint", "probe", "assembly"}, "receipt fields")
    need(r["base"] == ORIGIN and r["part"] == part and r["checker"] == kernel.CHECKER, "checker and source")
    order, identity = fingerprint(data, r["products"])
    need(identity == r["identity"], "compiler")
    need(set(r["assembly"]) == set(EXTRAS), "strict assembly")
    for name, names in ((TABLE, GOALS[4:6]), (FINAL, GOALS[6:])):
        text = kernel.check_run(r["assembly"][name], command(name))
        stock.axioms(text, names)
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
    audit = kernel.check_run(r["endpoint"], ["lean", *FLAGS, "InspectLine.lean"])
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
    axes, checked = common()
    incoming = args.work.parent / "Certified"
    need({p.relative_to(incoming) for p in incoming.rglob("*.olean")} ==
         {ch.file_for(n).with_suffix(".olean") for n in checked}, "layout")
    for n, outputs in checked.items():
        path = ch.file_for(n)
        item = incoming / path
        need(item.read_bytes() == src[n] and cc.products(item) == outputs, n + " signed object")
        if n in axes[5]:
            for ext in (".lean", *outputs):
                os.link(item.with_suffix(ext), (obj / path).with_suffix(ext))
    files = {n: cc.products(obj / ch.file_for(n)) for n in src if n not in EXTRAS}
    need(all((obj / ch.file_for(n)).read_bytes() == src[n] for n in files), "prebuilt inputs")
    _, expected = fingerprint(data, files, initial=True)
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

    assembly = {}
    for n in EXTRAS:
        p = obj / ch.file_for(n)
        need(not p.exists() and not cc.products(p), "fresh " + n)
        p.write_bytes(src[n])
        assembly[n] = execute(command(n))
        files[n] = cc.products(p)
    order, _ = fingerprint(data, files)
    unchanged()
    root = inspect("InspectLine.lean", endpoint())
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
                            products=files, assembly=assembly, inspections=checks, kernel=records,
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
    data = inputs()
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
        todo = [n for n in order if n not in common()[1]]
        checked = [n for part in STAGES for _, _, names in batches(todo, part) for n in names]
        need(sorted(checked) == sorted(todo) and len(todo) == 382 and len(order) == 531 and order[-1] == FINAL, "scope")
        print("All fixed lower coefficients", len(checked), "additional modules", len(GOALS), "goals")


if __name__ == "__main__":
    main()
