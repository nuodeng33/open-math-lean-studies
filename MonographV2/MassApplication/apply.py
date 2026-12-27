"""Check the two original degrees at the second pencil in a single import environment."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / n) for n in ("PencilKernel", "TiedConclusion")]
import replay_kernel as pk
import join as jt

cc, ch, stock = jt.cc, jt.ch, jt.stock
need, canon, sha = jt.require, jt.canon, jt.digest
FINAL = "SecondActualEven"
END = "33972d9caab56ee298f45e4442d88804873a04d4061ebb063ac9ba593f455eaa"
GOALS = ["MultiplicationBudget.BReflection.Semilinear." + k for k in ("second_mass_even", "d0_even")]
JOINT = "addbf5c657e5e2fea5d777fb72516a1ff69d35305a22e4b3db18444601232f82"


def inputs():
    p = pk.directions.inputs()
    second = pk.inputs("second")
    src, graph, flags = p[2].copy(), p[3].copy(), p[5].copy()
    limits = {"CF234", "CF236", "CF249", "CF275"}
    high = {"NW226", "NW238", "NW252"}
    fixed = set()
    finite = {n for n in src if n.partition(".")[0] in limits}
    order = list(TopologicalSorter(graph).static_order())
    for n in order:
        if n.partition(".")[0] not in limits | high and set(graph[n]) <= fixed:
            fixed.add(n)
    for n in reversed(order):
        if n in finite:
            finite.update(graph[n])
    for n, b in second[2].items():
        need(src.setdefault(n, b) == b and graph.setdefault(n, second[3][n]) == second[3][n]
             and flags.setdefault(n, second[5][n]) == second[5][n], "shared input " + n)
    need(p[1] == second[1] and (len(p[2]), len(second[2]), len(src)) == (1089, 1651, 2090),
         "parents and overlap")
    groups = {"finite": finite, "axis": fixed, "second": set(second[2]), "joint": set(p[2])}
    need([len(v) for v in groups.values()] == [168, 822, 1651, 1089], "partition")
    for names in groups.values():
        need(all(set(graph[n]) <= names for n in names), "parent import closure")
    raw = (MONO / "SecondAssembly/Lean/SecondActualEven.lean").read_bytes()
    need(sha(raw) == END and set(ch.IMPORT.findall(raw.decode())) <= src.keys(), "conclusion input")
    return p[1], src, graph, flags, sorted(set(p[4]) | set(second[4])), raw, groups


def identity(data):
    return dict(lean=pk.VERSION, compiler=jt.LEAN, pins=data[0], flags=cc.FLAGS)


def check_parents(data, table):
    _, src, graph, flags, _, _, groups = data
    refs = {}
    need(set(table) == set(src), "object count")
    ih = sha(canon(identity(data)))
    for n in TopologicalSorter(graph).static_order():
        products = table[n]
        need(".olean" in products and products.keys() <= set(cc.FILETYPES) and
             all(re.fullmatch("[0-9a-f]{64}", s) for s in products.values()), "parent files " + n)
        goal = dict(input=sha(src[n]), imports={m: refs[m] for m in graph[n]}, environment=ih)
        if flags[n] != cc.FLAGS:
            goal["legacy_flags"] = flags[n]
        refs[n] = sha(canon([goal, products]))
    for part, names in groups.items():
        pin = JOINT if part == "joint" else pk.FAMILIES[part][1]
        need(sha(canon({n: refs[n] for n in names})) == pin, part + " inputs differ")


def audit_source():
    return stock.inspection([FINAL], GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")


def extra_batches(data):
    parts = data[-1]
    rest = parts["joint"] - parts["second"] - parts["axis"] - parts["finite"]
    need(len(rest) == 106, "remaining directions")
    return list(pk.pl.groups(sorted(rest | {FINAL})))


def checked(record, args):
    need(set(record) == {"command", "exit", "output", "seconds"} and record["command"] == args
         and type(record["exit"]) is int and record["exit"] == 0, "command")
    need(type(record["seconds"]) in (float, int) and 0 <= record["seconds"] < float("inf"), "time")
    stock.clean(record["output"], "log")
    return record["output"]


def compile_args():
    return [*cc.FLAGS, "-o", FINAL + ".olean", FINAL + ".lean"]


def verify(data, r):
    need(set(r) == {"identity", "checker", "table", "source", "output", "strict", "probe", "audit",
                    "replay"}, "receipt schema")
    need(r["identity"] == identity(data) and r["checker"] == jt.CHECKER, "compiler")
    check_parents(data, r["table"])
    need(r["source"] == END and ".olean" in r["output"] and set(r["output"]) <= set(cc.FILETYPES)
         and all(re.fullmatch("[0-9a-f]{64}", h) for h in r["output"].values()), "strict products")
    statements = stock.axioms(checked(r["strict"], compile_args()), GOALS)
    need(r["probe"] == sha(audit_source()), "inspection input")
    audit = checked(r["audit"], [*cc.FLAGS, "SecondInspection.lean"])
    rows, reports = stock.read_audit(audit.strip(), [FINAL], GOALS)
    need(rows[FINAL][1] >= len(GOALS) and statements == reports, "endpoint check")
    batches = extra_batches(data)
    need(len(batches) == len(r["replay"]), "batch count")
    for record, (targets, names) in zip(r["replay"], batches):
        log = checked(record, ["-v", *targets])
        stock.check_kernel(log, names)
    return dict(modules=2091, shared=650, additional_replays=107, declarations=rows,
                conclusions=statements, batches=len(batches))


def run(data, args):
    obj, folder = args.work / "Objects", args.work / "Report"
    for p in obj, folder:
        p.mkdir(exist_ok=False, parents=True)
    env, ident = cc.environment(args.bin, args.packages, obj, data[0])
    need(ident == identity(data) and cc.file_hash(args.bin / "leanchecker") == jt.CHECKER, "binaries")
    table = {}
    for kind, parent in [("second", args.second), ("joint", args.direction)]:
        for n in sorted(data[-1][kind]):
            p = parent / "Objects" / ch.file_for(n)
            need(p.read_bytes() == data[1][n], n + " cached bytes")
            files = cc.products(p)
            if n not in table:
                table[n] = files
                jt.transfer(p, obj / ch.file_for(n), files)
            else:
                need(table[n] == files, n + " different overlapping products")
    check_parents(data, table)
    print("Matched all 650 shared modules and the four recursive digests", flush=True)
    target = obj / (FINAL + ".lean")
    target.write_bytes(data[5])
    lean = args.bin / "lean"
    strict = jt.checked([lean, *compile_args()], obj, env, "second mass")
    print(strict["output"], flush=True)
    outputs = cc.products(target)
    probe = obj / "SecondInspection.lean"
    probe.write_bytes(audit_source())
    inspection = jt.checked([lean, *cc.FLAGS, probe.name], obj, env, "declaration audit")
    replays = []
    for names, expanded in extra_batches(data):
        one = jt.checked([args.bin / "leanchecker", "-v", *names], obj, env, "batch " + names[0])
        stock.check_kernel(one["output"], expanded)
        replays.append(one)
    for n in table:
        p = obj / ch.file_for(n)
        need(p.read_bytes() == data[1][n] and cc.products(p) == table[n], n + " changed")
    need(target.read_bytes() == data[5] and cc.products(target) == outputs and probe.read_bytes() ==
         audit_source(), "endpoint changed")
    raw = stock.encode(dict(identity=ident, checker=jt.CHECKER, table=table, source=END, output=outputs,
                            strict=strict, probe=sha(audit_source()), audit=inspection, replay=replays))
    summary = verify(data, stock.unpack(raw))
    summary.update(receipt=sha(raw))
    cc.save(folder / "Receipt.b64", raw)
    cc.save(folder / "Report.json", canon(summary))
    print("VERIFIED", summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("work", "bin", "packages", "direction", "second", "verify"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--sha")
    args = parser.parse_args()
    data = inputs()
    if args.imports:
        print(*[n for n in data[4] if n.startswith("Mathlib.")], sep="\n")
    elif args.verify:
        raw = args.verify.read_bytes()
        need(sha(raw) == args.sha, "receipt digest")
        print(verify(data, stock.unpack(raw)))
    elif args.work:
        need(all(p and p.is_absolute() for p in (args.bin, args.packages, args.work, args.direction,
                                                args.second)), "absolute paths")
        need(not args.work.resolve().is_relative_to(MONO.parent), "separate output directory")
        run(data, args)
    else:
        print("Parent modules", len(data[1]), "additional batches", len(extra_batches(data)))


if __name__ == "__main__":
    main()
