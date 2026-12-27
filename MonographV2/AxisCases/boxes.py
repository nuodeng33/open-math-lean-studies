"""Compile and independently replay all signed monomial boxes in degree 56."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / n) for n in ("PlaneKernel", "RealInputs")]
import parents
import plane_replay as kernel

cc, ch, stock = parents.cc, parents.ch, kernel.stock
sha, canon, need, FLAGS = ch.digest, cc.canon, ch.require, cc.FLAGS
PIN = "1a947dcd9571a33cd9dc32f397cdc5378d3904705a91fbe46e3262690d4a076c"
CORE = "AllAxes56.Core"
ROOT = "c2c127af19ab7079b7a821681ed0382c0e269ce6cf117f41fc98dbbfab7a26f2"
PARTS = tuple("Box" + str(i) for i in range(10))


def inputs():
    _, pins, src, graph, libs, flags = parents.inputs("axis")
    p = HERE / "Cases.json"
    need(cc.file_hash(p) == PIN, "axis input digest")
    ids = ch.loads(p)
    expected = {f"J{j:02d}{s}" for j in range(6, 55) for s in ("P" if j % 2 else "PN")}
    need(set(ids) == expected and len(ids) == 74, "signed pairs")
    cases = []
    for tag in sorted(ids):
        name = "AllAxes56." + tag
        path = ch.file_for(name)
        if name not in src:
            src[name] = (HERE / "Lean" / path).read_bytes()
            flags[name] = parents.BOX
            graph[name] = [CORE]
        need(sha(src[name]) == ids[tag] and graph[name] == [CORE], name + " source")
        text = src[name].decode()
        j, s = int(tag[1:3]), (1 if tag.endswith("P") else -1)
        need(ch.IMPORT.findall(text) == [CORE] and f"namespace {name}\n" in text and
             f"theorem axis : AxisBox {j} ({s}) :=" in text and
             not re.search(r"(?m)^\s*(?:axiom|unsafe)\b|\b(?:native_decide|sorryAx|admit|sorry)\b",
                           text), name + " statement")
        cases.append(name)
    need(len(src) == 149, "import population")
    return pins, src, graph, flags, libs, cases


def selection(data, part):
    *_, cases = data
    chosen = cases[PARTS.index(part)::len(PARTS)]
    base = sorted(set(data[1]) - set(cases))
    need(len(base) == 75, "parents")
    return base, chosen


def fingerprint(data, part, files):
    pins, src, graph, flags = data[:4]
    base, names = selection(data, part)
    need(set(files) == set(base + names), "object list")
    identity = dict(lean=kernel.VERSION, compiler=kernel.LEAN, pins=pins, flags=FLAGS)
    env_hash = sha(canon(identity))
    refs = {}
    for n in TopologicalSorter({n: graph[n] for n in files}).static_order():
        products = files[n]
        need(".olean" in products and set(products) <= set(cc.FILETYPES) and
             all(re.fullmatch("[a-f0-9]{64}", h) for h in products.values()), n + " products")
        goal = dict(input=sha(src[n]), environment=env_hash, imports={d: refs[d] for d in graph[n]})
        if flags[n] != FLAGS:
            goal["legacy_flags"] = flags[n]
        refs[n] = sha(canon([goal, products]))
    need(refs[CORE] == ROOT, "original center and chart")
    return identity, refs


def probe(names):
    goals = ["AllAxes56.certified", *[n + ".axis" for n in names]]
    return goals, stock.inspection([CORE, *names], goals)


def replay_groups(data, part):
    base, names = selection(data, part)
    if part == PARTS[0]:
        yield from kernel.groups(base)
    for n in names:
        yield [n], [n]


def verify(data, part, report):
    need(set(report) == {"part", "products", "identity", "checker", "probe", "audit", "strict",
                         "kernel"}, "receipt fields")
    need(report["part"] == part and report["checker"] == kernel.CHECKER, "program")
    identity, refs = fingerprint(data, part, report["products"])
    need(report["identity"] == identity, "environment")
    _, roots = selection(data, part)
    need(set(report["strict"]) == set(roots), "strict cases")
    for n in roots:
        row = report["strict"][n]
        need(set(row) == {"flags", "log", "exit", "result"} and row["result"] == refs[n] and
             row["flags"] == parents.BOX and type(row["exit"]) is int and row["exit"] == 0,
             "case receipt " + n)
        stock.clean(row["log"], n)
        stock.axioms(row["log"], [n + ".axis"])
    goals, b = probe(roots)
    need(report["probe"] == sha(b), "inspection program")
    log = kernel.check_run(report["audit"], ["lean", *FLAGS, "CheckPositions.lean"])
    rows, conclusions = stock.read_audit(log.strip(), [CORE, *roots], goals)
    for n in roots:
        need(rows[n][1] >= 110, n + " incomplete proof table")
        need(conclusions[n + ".axis"] == stock.axioms(report["strict"][n]["log"],
             [n + ".axis"])[n + ".axis"], n + " axiom report")
    batches = list(replay_groups(data, part))
    need(len(report["kernel"]) == len(batches), "checker count")
    for record, (targets, expected) in zip(report["kernel"], batches):
        out = kernel.check_run(record, ["leanchecker", "-v", *targets])
        stock.check_kernel(out, expected)
    return dict(part=part, boxes=len(roots), modules=len(refs), batches=len(batches),
                conclusions=conclusions, rows=rows)


def run(data, args):
    part = args.part
    base, roots = selection(data, part)
    pins, src, graph, flags = data[:4]
    work = args.work
    obj, records = work / "Objects", work / "Records"
    results = work / "Proof"
    results.mkdir(exist_ok=False, parents=True)
    names = base + roots
    cc.build(args, dict(files=roots, roots=roots), pins, {n: src[n] for n in names},
             {n: graph[n] for n in names}, flags)
    env, identity = cc.environment(args.bin, args.packages, obj, pins)
    table = {n: cc.products(obj / ch.file_for(n)) for n in names}
    expected, hashes = fingerprint(data, part, table)
    need(identity == expected and cc.file_hash(args.bin / "leanchecker") == kernel.CHECKER,
         "binary hashes")
    need(hashes == ch.loads(work / "Report/Summary.json")["results"], "compiled hashes")
    strict = {}
    for n in roots:
        saved = ch.loads(records / (n + ".json"))
        raw = (records / (n + ".log")).read_bytes()
        rel = ch.file_for(n)
        need(saved["command"][1:] == [*parents.BOX, "-o", rel.with_suffix(".olean").as_posix(),
                                    rel.as_posix()] and saved["log"] == sha(raw), n + " build")
        strict[n] = dict(flags=parents.BOX, log=raw.decode(), exit=saved["exit"], result=hashes[n])

    def execute(cmd):
        start = time.monotonic()
        proc = subprocess.run([args.bin / cmd[0], *cmd[1:]], env=env, cwd=obj, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2300)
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

    _, statement = probe(roots)
    audit = inspect("CheckPositions.lean", statement)
    runs = []
    for targets, expanded in replay_groups(data, part):
        r = execute(["leanchecker", "-v", *targets])
        stock.check_kernel(r["text"], expanded)
        runs.append(r)
        cc.save(results / "Kernel.json", canon(runs))
    for n in names:
        f = obj / ch.file_for(n)
        need(f.read_bytes() == src[n] and cc.products(f) == table[n], "changed " + n)
    raw = stock.encode(dict(part=part, products=table, identity=identity, checker=kernel.CHECKER,
                            probe=sha(statement), audit=audit, kernel=runs, strict=strict))
    done = verify(data, part, stock.unpack(raw))
    done["sha256"] = sha(raw)
    cc.save(results / "Receipt.b64", raw)
    cc.save(results / "Accepted.json", canon(done))
    for n in names if part == PARTS[0] else roots:
        rel = ch.file_for(n)
        dest = work / "Boxes" / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        for ext in (".lean", *table[n]):
            os.link((obj / rel).with_suffix(ext), dest.with_suffix(ext))
    print("Verified", done, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part", choices=PARTS)
    p.add_argument("--jobs", type=int, choices=[1], default=1)
    p.add_argument("--imports", action="store_true")
    p.add_argument("--sha")
    for name in ("work", "packages", "bin", "verify"):
        p.add_argument("--" + name, type=Path)
    a = p.parse_args()
    data = inputs()
    if a.imports:
        print(*[s for s in data[4] if s.startswith("Mathlib.")], sep="\n")
    elif a.verify:
        b = a.verify.read_bytes()
        need(a.part and sha(b) == a.sha, "receipt")
        print(verify(data, a.part, stock.unpack(b)))
    elif a.work:
        need(a.part and all(t.is_absolute() for t in (a.work, a.bin, a.packages)) and
             not a.work.resolve().is_relative_to(MONO.parent), "work directory")
        run(data, a)
    else:
        coverage = [n for part in PARTS for _, expanded in replay_groups(data, part) for n in expanded]
        need(sorted(coverage) == sorted(data[1]), "kernel coverage")
        print("Signed boxes", len(data[5]), "modules", len(coverage))


if __name__ == "__main__":
    main()
