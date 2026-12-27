"""Replay the exact actual-plane closure with the Lean 4.37.1 stock checker."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE.parent / name) for name in ("PlaneChecks", "LargeJobs")]
import planes
import jobs as stock
from check import canon, environment, file_hash, products, FLAGS, save

require = planes.require
ch = planes.ch
FINAL = "OrderedPlaneSection"
GOALS = ["MultiplicationBudget.DropUnion." + suffix for suffix in
         ("generic_B_even_of_degree", "empty_zeros_of_degree", "nonvanishing_section_of_degree")]
PIN = "a583a8956b5679430866c1e9531b70738da638d8b648e0daa843e38d8cbbea58"
REV = "80f54ea8a6e67a61cac07f09dd6665b0189575f3"
LEAN = "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
CHECKER = "437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0"
VERSION = "Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit " + ch.LEAN + ", Release)"


def fingerprint(data, files):
    _, pins, src, graph, _, flags = data
    order = list(TopologicalSorter(graph).static_order())
    require(len(order) == 1222 and order[-1] == FINAL and set(files) == set(order), "inventory")
    refs = {}
    identity = dict(lean=VERSION, compiler=LEAN, pins=pins, flags=FLAGS)
    envhash = ch.digest(canon(identity))
    for name in order:
        result = files[name]
        require(".olean" in result and set(result) <= {".olean", ".olean.server", ".olean.private",
                ".ir", ".ir.sig"} and all(re.fullmatch("[a-f0-9]{64}", x) for x in result.values()),
                name + " products")
        goal = dict(input=ch.digest(src[name]), environment=envhash,
                    imports={d: refs[d] for d in graph[name]})
        if flags[name] != FLAGS:
            goal["legacy_flags"] = flags[name]
        refs[name] = ch.digest(canon([goal, result]))
    require(refs[FINAL] == PIN, "source, compilation inputs or output changed")
    return order, identity


def probe():
    return stock.inspection([FINAL], GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")

def groups(order):
    group, names, assigned = [], [], set()
    for n in sorted(order):
        if n in assigned:
            continue
        family = sorted(k for k in order if k == n or k.startswith(n + "."))
        if names and len(names) + len(family) > 28:
            yield group, names
            group, names = [], []
        group.append(n)
        names.extend(family)
        assigned.update(family)
    if names:
        yield group, names
    require(assigned == set(order), "family coverage")


def check_run(run, cmd):
    require(set(run) == {"command", "text", "seconds", "exit"}, "run data")
    require(run["command"] == cmd and type(run["exit"]) is int and run["exit"] == 0, "invocation")
    require(type(run["seconds"]) in (float, int) and 0 <= run["seconds"] < float("inf"), "duration")
    stock.clean(run["text"], "transcript")
    return run["text"]


def verify(data, report):
    require(set(report) == {"identity", "checker", "audit", "kernel", "probe", "products", "source_build"},
            "record fields")
    order, identity = fingerprint(data, report["products"])
    require(report["identity"] == identity and report["checker"] == CHECKER, "toolchain")
    require(report["source_build"] == REV and report["probe"] == ch.digest(probe()), "source pins")
    text = check_run(report["audit"], ["lean", *FLAGS, "PlaneAudit.lean"])
    rows, goals = stock.read_audit(text.strip(), [FINAL], GOALS)
    require(rows[FINAL][1] >= 3, "section theorem counts")
    batches = list(groups(order))
    require(len(report["kernel"]) == len(batches), "batch count")
    checked = []
    for run, (targets, names) in zip(report["kernel"], batches):
        log = check_run(run, ["leanchecker", "-v", *targets])
        stock.check_kernel(log, names)
        checked.extend(names)
    require(sorted(checked) == sorted(order), "missing or repeated module")
    return dict(modules=len(order), batches=len(batches), conclusions=goals, declarations=rows)


def build(data, args):
    obj = args.work / "Objects"
    logs = args.work / "Replay"
    logs.mkdir(exist_ok=False)
    env, identity = environment(args.bin, args.packages, obj, data[1])
    files = {n: products(obj / ch.file_for(n)) for n in data[2]}
    order, expected = fingerprint(data, files)
    require(identity == expected and file_hash(args.bin / "leanchecker") == CHECKER, "binaries")
    require(set(p.relative_to(obj) for p in obj.rglob("*.olean")) ==
            {ch.file_for(m).with_suffix(".olean") for m in order}, "object tree")

    def unchanged():
        for n, raw in data[2].items():
            f = obj / ch.file_for(n)
            require(f.read_bytes() == raw and products(f) == files[n], "changed " + n)

    def execute(cmd, label):
        t = time.monotonic()
        ret = subprocess.run([args.bin / cmd[0], *cmd[1:]], cwd=obj, env=env, timeout=1800,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        duration = round(time.monotonic() - t, 3)
        print(label, ret.returncode, duration, flush=True)
        if ret.returncode:
            print(ret.stdout.decode("utf8", "replace")[-1200:], flush=True)
        rec = dict(command=cmd, text=ret.stdout.decode("utf8"), seconds=duration, exit=ret.returncode)
        check_run(rec, cmd)
        return rec

    unchanged()
    path = obj / "PlaneAudit.lean"
    save(path, probe())
    audit = execute(["lean", *FLAGS, path.name], "audit")
    require(path.read_bytes() == probe(), "probe changed")
    stock.read_audit(audit["text"].strip(), [FINAL], GOALS)
    records = []
    for targets, names in groups(order):
        record = execute(["leanchecker", "-v", *targets], "batch " + str(len(records) + 1))
        stock.check_kernel(record["text"], names)
        records.append(record)
        save(logs / "Kernels.json", canon(records))
    unchanged()
    report = dict(identity=identity, checker=CHECKER, products=files, probe=ch.digest(probe()),
                  source_build=REV, kernel=records, audit=audit)
    raw = stock.encode(report)
    summary = verify(data, stock.unpack(raw))
    save(logs / "Receipt.b64", raw)
    summary.update(sha256=ch.digest(raw), bytes=len(raw))
    save(logs / "Accepted.json", canon(summary))
    print("VERIFIED", summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--sha")
    args = parser.parse_args()
    data = planes.inputs()
    if args.imports:
        print(*[n for n in data[4] if n.startswith("Mathlib.")], sep="\n")
    elif args.verify:
        raw = args.verify.read_bytes()
        require(ch.digest(raw) == args.sha, "receipt")
        print(verify(data, stock.unpack(raw)))
    elif args.work:
        require(sys.platform == "linux" and args.work.is_absolute()
                and not args.work.resolve().is_relative_to(ROOT), "use a separate Linux work directory")
        build(data, args)
    else:
        names = list(TopologicalSorter(data[3]).static_order())
        print("Graph", len(names), "batches", len(list(groups(names))))


if __name__ == "__main__":
    main()
