"""Replay the exact second-pencil and direction closures with the Lean 4.37.1 stock checker."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import os
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE.parent / name) for name in ("PlaneKernel", "LargeJobs", "PoleChecks", "DirectionChecks")]
import plane_replay as pl
import poles
import directions
import jobs as stock
from check import canon, environment, file_hash, products, FLAGS, save

require = pl.require
ch = pl.ch
LEAN, VERSION, CHECKER = pl.LEAN, pl.VERSION, pl.CHECKER
check_run = pl.check_run


FAMILIES = {
    "axis": (822, "36ff16798dd87d8070c032fbf3dac036d2cade74c51444f4065d474016483a03", "a7557264ec03ac7883f1a7126e30aa52c3c2e0ea",
             "SecondPoleLinkPeakDirection193",
             "MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31.axis193"),
    "finite": (168, "abd485d29def941bbe4204ced011f0e3c86697ab2a34a71c317af4b2eb980430", "a7557264ec03ac7883f1a7126e30aa52c3c2e0ea",
               "CF234.Final", "MultiplicationBudget.BReflection.System234.sys234_reflection_tenth_complete_te0300b_c_unit_ideal"),
    "second": (1651, "b093c972e28f2fb6ecaa8fe99e295944baa042c9fd841cb90ecba6cc876135b6", "54eb915b62fb00cab2385402debf78f0aac0f1d3",
               "SecondPoleLinkPeakDirectionParity",
               "MultiplicationBudget.BReflection.Semilinear.I₂_even_of_direction_certificates"),
}


def inputs(part):
    data = poles.inputs() if part == "second" else directions.inputs()
    _, pins, source, graph, libs, flags = data
    order = list(TopologicalSorter(graph).static_order())
    if part == "second":
        want = {FAMILIES[part][3]}
    else:
        finite = {"CF234", "CF236", "CF249", "CF275"}
        wide = {"NW226", "NW238", "NW252"}
        if part == "axis":
            want = set()
            for n in order:
                if n.partition(".")[0] not in finite | wide and set(graph[n]) <= want:
                    want.add(n)
        else:
            want = {n for n in order if n.partition(".")[0] in finite}
    for n in reversed(order):
        if n in want:
            want.update(graph[n])
    require(len(want) == FAMILIES[part][0], "import coverage")
    return part, pins, {n: source[n] for n in sorted(want)}, {n: graph[n] for n in sorted(want)}, libs, flags


def endpoint(part):
    return FAMILIES[part][3], [FAMILIES[part][4]]


def fingerprint(data, files):
    part, pins, src, graph, _, flags = data
    order = list(TopologicalSorter(graph).static_order())
    require(len(order) == FAMILIES[part][0] and set(files) == set(order), "inventory")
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
    require(ch.digest(canon(refs)) == FAMILIES[part][1], "source, compilation inputs or output changed")
    return order, identity


def probe(part):
    FINAL, GOALS = endpoint(part)
    return stock.inspection([FINAL], GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")

def verify(data, report):
    FINAL, GOALS = endpoint(data[0])
    require(set(report) == {"identity", "checker", "audit", "kernel", "probe", "products", "source_build"},
            "record fields")
    order, identity = fingerprint(data, report["products"])
    require(report["identity"] == identity and report["checker"] == CHECKER, "toolchain")
    require(report["source_build"] == FAMILIES[data[0]][2] and report["probe"] == ch.digest(probe(data[0])), "source pins")
    text = check_run(report["audit"], ["lean", *FLAGS, "PencilAudit.lean"])
    rows, goals = stock.read_audit(text.strip(), [FINAL], GOALS)
    require(rows[FINAL][1] >= 1, "section theorem counts")
    batches = list(pl.groups(order))
    require(len(report["kernel"]) == len(batches), "batch count")
    checked = []
    for run, (targets, names) in zip(report["kernel"], batches):
        log = check_run(run, ["leanchecker", "-v", *targets])
        stock.check_kernel(log, names)
        checked.extend(names)
    require(sorted(checked) == sorted(order), "missing or repeated module")
    return dict(modules=len(order), batches=len(batches), conclusions=goals, declarations=rows)


def build(data, args):
    FINAL, GOALS = endpoint(data[0])
    cache, obj = args.work / "Objects", args.work / "Selected"
    obj.mkdir(exist_ok=False)
    for module, source in data[2].items():
        s = cache / ch.file_for(module)
        need_dest = obj / ch.file_for(module)
        require(s.read_bytes() == source, "parent source " + module)
        need_dest.parent.mkdir(exist_ok=True, parents=True)
        for ext in (".lean", *poles.cc.FILETYPES):
            f = s.with_suffix(ext)
            if f.is_file():
                require(not f.is_symlink(), "parent input")
                os.link(f, need_dest.with_suffix(ext))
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
    path = obj / "PencilAudit.lean"
    save(path, probe(data[0]))
    audit = execute(["lean", *FLAGS, path.name], "audit")
    require(path.read_bytes() == probe(data[0]), "probe changed")
    stock.read_audit(audit["text"].strip(), [FINAL], GOALS)
    records = []
    for targets, names in pl.groups(order):
        record = execute(["leanchecker", "-v", *targets], "batch " + str(len(records) + 1))
        stock.check_kernel(record["text"], names)
        records.append(record)
        save(logs / "Kernels.json", canon(records))
    unchanged()
    report = dict(identity=identity, checker=CHECKER, products=files, probe=ch.digest(probe(data[0])),
                  source_build=FAMILIES[data[0]][2], kernel=records, audit=audit)
    raw = stock.encode(report)
    summary = verify(data, stock.unpack(raw))
    save(logs / "Receipt.b64", raw)
    summary.update(sha256=ch.digest(raw), bytes=len(raw))
    save(logs / "Accepted.json", canon(summary))
    print("VERIFIED", summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=FAMILIES, required=True)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--sha")
    args = parser.parse_args()
    data = inputs(args.part)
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
        print("Graph", len(names), "batches", len(list(pl.groups(names))))


if __name__ == "__main__":
    main()
