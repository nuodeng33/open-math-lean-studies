"""Connect the two unit-ideal computations to the tied-point exclusion in Lean."""
from __future__ import annotations

import argparse
import base64
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zlib

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / "Chapter03Checks"), str(MONO / "LargeJobs")]
import check as cc
import jobs as stock

ch = cc.chapter
require = ch.require
digest = ch.digest
canon = cc.canon
FINAL = "FirstPoleTiedCertificate"
REDUCTION = "FirstPoleTiedFinalReduction"
GOALS = ["MultiplicationBudget.BReflection.Balanced." + x for x in ("main_actual", "no_tied")]
CP = MONO / "Compact019Receipts/all.b64"
TB = MONO / "TiedBigReceipts/Receipt.b64"
CHECKED = {
    CP: "e117ec004485c67ac186350c24b53585de6682a3539c8f3b997793c0b6086283",
    TB: "db25c12ed670e2a1598bdd0ba62c121be11fccb1b5c1338852721a34389362d8",
}
PIN = "e340ac66dc93583118a7c02fb68a04afc7bc06ab2d91c338eb02ea2c7e8666e0"
LEAN = "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490"
CHECKER = "437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0"


def read_record(path):
    raw = path.read_bytes()
    require(digest(raw) == CHECKED[path], "unrecognized parent receipt")
    return json.loads(zlib.decompress(base64.b64decode(raw, validate=True)))


def read_parents(pins):
    a, b = read_record(CP), read_record(TB)
    ia, ib = a["identity"], b["identity"]
    require(ia["pins"] == ib["packages"] == pins, "libraries")
    require(ia["version"] == ib["version"] and ch.LEAN in ia["version"], "toolchain")
    require(ia["flags"] == ib["flags"] == cc.FLAGS + ["-DElab.async=false"], "parent flags")
    require(a["compiler"] == dict(lean=LEAN, leanchecker=CHECKER), "executables")
    aa = {n: dict(source=r["source"], parts=r["artifacts"]) for n, r in a["objects"].items()}
    bb = b["after"]
    require((len(aa), len(bb), len(aa.keys() & bb.keys())) == (1160, 384, 11), "parent counts")
    require("NW019T.Final" in aa and "TiedBig.All" in bb, "endpoints")
    for n in aa.keys() & bb.keys():
        require(aa[n] == bb[n], "inconsistent parent objects " + n)
    return aa, bb, ia["version"]


def closure(graph, root):
    found = {}

    def visit(n):
        if n not in found:
            found[n] = graph[n]
            for dep in graph[n]:
                visit(dep)

    visit(root)
    return list(TopologicalSorter(found).static_order())


def inputs():
    _, pins, source, graph, libs, settings = cc.inputs("places")
    aa, bb, version = read_parents(pins)
    order = closure(graph, REDUCTION)
    known = {**aa, **bb}
    require(len(order) == 785 and len(known.keys() & set(order)) == 24, "reduction graph")
    for n in known.keys() & set(order):
        require(known[n]["source"] == digest(source[n]), n + " shared source")
    raw = (HERE / (FINAL + ".lean")).read_bytes()
    require(digest(raw) == "7a7dc108d13d1d357a9bc4b82aaeaa8aa10cf3086711e5ffe1e3292a5c956bd8", "unexpected conclusion")
    require(ch.IMPORT.findall(raw.decode()) == [REDUCTION, "NW019T.Final", "TiedBig.All"], "join inputs")
    return pins, source, graph, libs, settings, aa, bb, version, order, raw


def verify_file(obj, expected, name):
    require(".olean" in expected and cc.products(obj) == expected, "object bundle " + name)


def read_candidates(order, cache, source, graph, settings, identity):
    """The reduction's SHA binds every ancestor's source, flags, imports and products."""
    table, refs = {}, {}
    for name in order:
        stem = cache / "Records" / name
        row = ch.loads(Path(str(stem) + ".json"))
        spec = dict(input=digest(source[name]), environment=digest(canon(identity)),
                    imports={n: refs[n] for n in graph[name]})
        if settings[name] != cc.FLAGS:
            spec["legacy_flags"] = settings[name]
        require(row["goal"] == spec and row["module"] == name and row["exit"] == 0, name + " request")
        where = cache / "Objects" / ch.file_for(name)
        require(cc.file_hash(where) == spec["input"], name + " source")
        verify_file(where, row["files"], name)
        log = Path(str(stem) + ".log").read_bytes()
        require(digest(log) == row["log"], name + " transcript")
        stock.clean(log.decode(), name)
        refs[name] = digest(canon([spec, row["files"]]))
        table[name] = row["files"]
    require(refs[REDUCTION] == PIN, "unrecognized reduction dependency graph")
    return table


def transfer(src, dest, parts):
    dest.parent.mkdir(parents=True, exist_ok=True)
    for end in (".lean", *parts):
        require(end == ".lean" or end in cc.FILETYPES, "illegal extension")
        f = src.with_suffix(end)
        require(f.is_file() and not f.is_symlink(), "missing file " + str(f))
        os.link(f, dest.with_suffix(end))


def checked(cmd, directory, env, title, seconds=1800):
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=directory, env=env, stdin=subprocess.DEVNULL,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=seconds)
    out = p.stdout.decode("utf8")
    elapsed = round(time.monotonic() - start, 2)
    print(title, p.returncode, elapsed, flush=True)
    if p.returncode:
        for line in out.splitlines()[-30:]:
            print("lean", line[:420])
    require(p.returncode == 0, title + " failed")
    stock.clean(out, title)
    return dict(command=[str(x) for x in cmd[1:]], exit=p.returncode, output=out, seconds=elapsed)

def stage(args, data):
    pins, source, graph, libs, settings, aa, bb, version, order, raw = data
    obj, logs = args.work / "Joined", args.work / "Reports"
    for path in obj, logs:
        path.mkdir(parents=True, exist_ok=False)
    env, identity = cc.environment(args.bin, args.packages, obj, pins)
    lean, checker = args.bin / "lean", args.bin / "leanchecker"
    require(version == identity["lean"] and identity["compiler"] == LEAN, "compiler")
    require(cc.file_hash(checker) == CHECKER, "stock replay program")
    table = read_candidates(order, args.cache, source, graph, settings, identity)
    print("Verified the reduction against its recursive input digest", PIN)
    book = {**aa, **bb}
    for group, folder in ((aa, args.compact), (bb, args.tied / "Build")):
        for n, info in group.items():
            p = folder / ch.file_for(n)
            require(cc.file_hash(p) == info["source"], n + " parent input")
            verify_file(p, info["parts"], n)
            if not (obj / ch.file_for(n)).exists():
                transfer(p, obj / ch.file_for(n), info["parts"])
        print("Parent inputs verified", len(group))

    records, changed, objects = {}, set(), {n: r["parts"] for n, r in book.items()}

    def compile_module(n, flags):
        rel = ch.file_for(n)
        cmd = [lean, *flags, "-o", rel.with_suffix(".olean"), rel]
        run = checked(cmd, obj, env, "strict " + n)
        records[n] = run
        objects[n] = cc.products(obj / rel)
        require(".olean" in objects[n], "missing output " + n)

    for n in order:
        p = obj / ch.file_for(n)
        if n in book:
            if table[n] != objects[n]:
                changed.add(n)
            continue
        if any(dep in changed for dep in graph[n]):
            p.parent.mkdir(exist_ok=True, parents=True)
            p.write_bytes(source[n])
            compile_module(n, settings[n])
            if table[n] != objects[n]:
                changed.add(n)
        else:
            transfer(args.cache / "Objects" / ch.file_for(n), p, table[n])
            objects[n] = table[n]

    print("Reused verified projects", len(objects), "differences", sorted(changed))
    target = obj / ch.file_for(FINAL)
    target.write_bytes(raw)
    compile_module(FINAL, cc.FLAGS)
    claims = stock.axioms(records[FINAL]["output"], GOALS)
    print(records[FINAL]["output"])
    kernel = checked([checker, "-v", FINAL], obj, env, "endpoint replay")
    stock.check_kernel(kernel["output"], [FINAL])
    probe = stock.inspection([FINAL], GOALS).removeprefix(b"module\n").replace(b"import all ", b"import ")
    probe_name = "AuditTiedConclusion.lean"
    (obj / probe_name).write_bytes(probe)
    audit = checked([lean, *cc.FLAGS, probe_name], obj, env, "endpoint audit")
    rows, axs = stock.read_audit(audit["output"].strip(), [FINAL], GOALS)
    require(axs == claims and rows[FINAL][1] >= 2, "endpoint audit agreement")
    print("Endpoint kernel and declaration checks", rows, claims)
    src = {n: r["source"] for n, r in book.items()}
    src.update({n: digest(source[n]) for n in order})
    src[FINAL] = digest(raw)
    require(set(src) == set(objects) and len(src) == 2295, "full import union")
    result = dict(identity=identity, receipt_hashes=list(CHECKED.values()), checker=CHECKER,
                  sources=src, products=objects, changed=sorted(changed), builds=records,
                  claims=claims, probe=digest(probe), audit=audit, kernel=kernel,
                  run=os.environ.get("GITHUB_RUN_ID"), revision=os.environ.get("GITHUB_SHA"),
                  reduction=PIN, counts=rows)
    cc.save(logs / "Endpoint.json", canon(result))

    def verify_after():
        for n in src:
            p = obj / ch.file_for(n)
            require(cc.file_hash(p) == src[n], "changed source " + n)
            verify_file(p, objects[n], n)

    verify_after()
    print("Endpoint and six ideal proofs connected in one environment")
    if not args.all:
        return

    # The two parent packets already include independent kernel checks.
    # Replay the rest of the reduction under the joined products.
    targets = [n for n in order if n not in book]
    require(len(targets) == 761, "replay population")
    batch_logs = []

    def replay_batch(names):
        try:
            run = checked([checker, "-v", *names], obj, env, "replay " + names[0], 900)
            stock.check_kernel(run["output"], names)
        except (ValueError, subprocess.TimeoutExpired):
            if len(names) < 2:
                raise
            half = len(names) // 2
            replay_batch(names[:half])
            replay_batch(names[half:])
            return
        batch_logs.append(run)
        cc.save(logs / "Kernel.json", canon(batch_logs))

    for i in range(0, len(targets), 24):
        replay_batch(targets[i:i + 24])
    require([n for r in batch_logs for n in r["command"][1:]] == targets, "replay order")
    verify_after()
    cc.save(logs / "Complete.json", canon(dict(endpoint=cc.file_hash(logs / "Endpoint.json"),
                                               replay=cc.file_hash(logs / "Kernel.json"),
                                               modules=len(src), checked=len(targets) + 1)))
    print("Integrated replay complete", len(src))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("work", "cache", "compact", "tied", "bin", "packages"):
        parser.add_argument("--" + flag, type=Path)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    data = inputs()
    if args.imports:
        imports = set(data[3]) | set(ch.loads(MONO / "Compact019/Plan.json")["imports"])
        for n in sorted(imports):
            if n.partition(".")[0] == "Mathlib":
                require(all(s.isidentifier() for s in n.split(".")), "external import")
                print(n)
        return
    print("Validated two receipts and the", len(data[-2]), "module reduction")
    if args.work:
        require(all(p and p.is_absolute() for p in [args.work, args.cache, args.compact, args.tied,
                                                    args.bin, args.packages]), "absolute paths required")
        require(not args.work.resolve().is_relative_to(MONO.parent), "use a separate working directory")
        stage(args, data)


if __name__ == "__main__":
    main()
