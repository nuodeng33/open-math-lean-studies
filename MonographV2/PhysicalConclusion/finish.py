"""Finish kernel replay of the 45-dimensional calculation with the two original endpoints."""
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
sys.path[:0] = [str(MONO / k) for k in ("Chapter03Checks", "LargeJobs", "PlaneKernel", "PhysicalFive")]
import check as cc
import jobs as stock
import plane_replay as kernel

sys.path.insert(0, str(MONO / "PhysicalKernel"))
import physical as base
import five
ch, need, sha, canon, FLAGS = cc.chapter, kernel.require, cc.chapter.digest, cc.canon, cc.FLAGS
LEAN, VERSION = kernel.LEAN, kernel.VERSION
INDEX = "04616d61d5850e3e853f01e693aeb4c4315bd12cb228677d9bd3dd6202f668d8"
PLAN = ch.loads(HERE / "Scope.json")
PIN = PLAN["products"]
ORIGIN = PLAN["revision"]
STAGES = ("One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight")
GOALS = PLAN["checks"]
EARLIER = set(base.PLAN["files"])
ADDED = set(PLAN["files"]) - EARLIER


def inputs():
    need(cc.file_hash(HERE / "Scope.json") == INDEX, "scope")
    _, pins, raw, links, _, opts = five.inputs()
    names = PLAN["files"]
    need(sorted(set(names)) == names and set(names) <= set(raw), "selected sources")
    need(len(EARLIER) == 1303 and EARLIER < set(names), "original partition")
    required = {"SevenActualFinal", "Chapter10RayCounts", "Chapter10PrintedBoxes", "ActualBothMinors",
                "PhysicalMarkedRays", "Chapter10SelectFinal", "SevenColumnAll", "RayMatricesAssemble"}
    need(required <= set(GOALS) <= ADDED, "named endpoints")
    audit = [a for goals in GOALS.values() for a in goals]
    need(len(audit) == len(set(audit)) and all(all(s.isidentifier() for s in a.split(".")) for a in audit),
         "repeated or malformed endpoint")
    src = {n: raw[n] for n in names}
    graph = {n: links[n] for n in names}
    need(all(set(ls) <= src.keys() for ls in graph.values()), "import closure")
    roots = sorted(set(src) - {n for ls in graph.values() for n in ls})
    need(roots == PLAN["roots"], "roots")
    external = {n for s in src.values() for n in ch.IMPORT.findall(s.decode()) if n not in src}
    return dict(files=names, roots=roots), pins, src, graph, sorted(external), {n: opts[n] for n in names}


def fingerprint(data, files):
    _, pins, src, graph, _, flags = data
    order = list(TopologicalSorter(graph).static_order())
    need(len(order) == len(PLAN["files"]) and set(files) == set(order), "inventory")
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
    need(sha(canon(refs)) == PIN, "source, compilation inputs or output changed")
    # All incoming records cover original source bytes, flags, products and imports recursively.
    inherited = {n: result for n, result in files.items() if n in EARLIER}
    previous, compiler = base.fingerprint(base.inputs(), inherited)
    need(compiler == identity and set(previous) == EARLIER, "different input graph")
    return order, identity


def selected(names):
    return [g for n in names for g in GOALS.get(n, [])]


def probe(names):
    return stock.inspection(names, selected(names)).removeprefix(b"module\n").replace(b"import all ", b"import ")


def census(text, names):
    audit, rest = [], []
    for line in text.splitlines():
        if line.startswith("AUDIT "):
            need(not rest, "audit after endpoints")
            audit.append(line)
        else:
            rest.append(line)
    rows = parse_audit("\n".join(audit), names)
    for n in names:
        need(rows[n][1] >= len(GOALS.get(n, [])), n + " missing theorems")
    goals = selected(names)
    if not goals:
        need(not any(rest), "unexpected axiom report")
        return rows, {}
    return rows, stock.axioms("\n".join(rest), goals)


parse_audit = base.parse_audit


def batches(order, part):
    # These are individual module names. There are no children hidden
    # behind a prefix supplied to leanchecker.
    keys = set(order)
    need(not any(".".join(n.split(".")[:i]) in keys for n in order for i in range(1, len(n.split(".")))),
         "overlapping module families")
    # Spread the costly integer checks across workers, preserving the
    # lexicographic order within each worker for reproducible probes.
    picked = sorted(set(order) - EARLIER)[STAGES.index(part)::len(STAGES)]
    return [(i, group, group) for i, t in enumerate(range(0, len(picked), 23))
            for group in [picked[t:t+23]]]


def verify(data, part, r):
    need(set(r) == {"base", "part", "checker", "identity", "products", "inspections", "kernel"}, "receipt fields")
    need(r["base"] == ORIGIN and r["part"] == part and r["checker"] == kernel.CHECKER, "checker and source")
    order, identity = fingerprint(data, r["products"])
    need(identity == r["identity"], "compiler")
    todo = batches(order, part)
    need(len(todo) == len(r["inspections"]) == len(r["kernel"]), "batch count")
    rows, claims = {}, {}
    for (i, targets, names), entry, run in zip(todo, r["inspections"], r["kernel"]):
        need(set(entry) == {"input", "run"} and entry["input"] == sha(probe(names)), "inspection input")
        log = kernel.check_run(entry["run"], ["lean", *FLAGS, f"Inspect{i:03d}.lean"])
        counts, goals = census(log, names)
        need(not (rows.keys() & counts.keys()) and not (claims.keys() & goals.keys()), "overlap")
        rows.update(counts)
        claims.update(goals)
        result = kernel.check_run(run, ["leanchecker", "-v", *targets])
        stock.check_kernel(result, names)
    return dict(part=part, modules=len(rows), batches=len(todo), declarations=sum(x[0] for x in rows.values()),
                theorems=sum(x[1] for x in rows.values()), rows=rows, goals=claims)


def run(data, args):
    logs = args.work / "Checked"
    original = args.work / "Objects"
    obj = args.work / "Verified"
    obj.mkdir(exist_ok=False)
    for n, b in data[2].items():
        path = ch.file_for(n)
        need((original / path).read_bytes() == b, "input " + n)
        dest = obj / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        for ext in (".lean", *cc.products(original / path)):
            os.link((original / path).with_suffix(ext), dest.with_suffix(ext))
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
    checks, records = [], []
    for i, targets, names in batches(order, args.part):
        source = probe(names)
        audit = inspect(f"Inspect{i:03d}.lean", source)
        census(audit["text"], names)
        checks.append(dict(input=sha(source), run=audit))
        record = execute(["leanchecker", "-v", *targets])
        stock.check_kernel(record["text"], names)
        records.append(record)
        cc.save(logs / "Kernel.json", canon(records))
    unchanged()
    raw = stock.encode(dict(base=ORIGIN, part=args.part, checker=kernel.CHECKER, identity=identity,
                            products=files, inspections=checks, kernel=records))
    done = verify(data, args.part, stock.unpack(raw))
    done["sha256"] = sha(raw)
    cc.save(logs / "Receipt.b64", raw)
    cc.save(logs / "Accepted.json", canon(done))
    print("VERIFIED", {k:v for k,v in done.items() if k not in ("rows", "goals")}, flush=True)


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
        checked = [n for part in STAGES for _, _, names in batches(order, part) for n in names]
        need(sorted(checked) == sorted(ADDED) and len(order) == len(EARLIER) + len(ADDED), "scope")
        print("Physical calculation", len(checked), "additional modules", sum(map(len, GOALS.values())), "goals")


if __name__ == "__main__":
    main()
