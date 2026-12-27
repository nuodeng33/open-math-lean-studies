"""Materialize either of the two reviewed parent graphs from pinned Lean sources."""
from __future__ import annotations

import argparse
from pathlib import Path
from types import SimpleNamespace
import sys

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / n) for n in ("TiedConclusion", "PlaneKernel")]
import join as jt
import plane_replay as pl

cc, ch, need = jt.cc, jt.ch, jt.require


def inputs(part):
    if part == "plane":
        return pl.planes.inputs(), None
    need(part == "places", "parent")
    pins, src, graph, libs, flags, _, _, _, order, _ = jt.inputs()
    plan = dict(roots=[jt.REDUCTION])
    return (plan, pins, {n: src[n] for n in order}, {n: graph[n] for n in order},
            libs, {n: flags[n] for n in order}), order


def prepare(args, data, order):
    plan, pins, source, graph, _, settings = data
    out = args.base / "verified"
    need(not out.exists() and not out.resolve().is_relative_to(MONO.parent), "work directory")
    obj = out / "Objects"
    records = out / "Records"
    obj.mkdir(parents=True)
    records.mkdir()
    _, identity = cc.environment(args.bin, args.packages, obj, pins)
    need(identity["lean"] == pl.VERSION and identity["compiler"] == jt.LEAN, "compiler")
    need(cc.file_hash(args.bin / "leanchecker") == jt.CHECKER, "checker")
    # check.build rechecks flags, dependency fingerprints, logs and product hashes.
    parent = args.base / "check-work"
    used = 0
    for name, raw in source.items():
        rel = ch.file_for(name)
        old = parent / "Objects" / rel
        meta = parent / "Records" / (name + ".json")
        log = parent / "Records" / (name + ".log")
        if not (old.is_file() and meta.is_file() and log.is_file() and old.read_bytes() == raw):
            continue
        row = ch.loads(meta)
        if (row["module"] != name or row["exit"] or row["log"] != cc.file_hash(log)
                or row["files"] != cc.products(old) or ".olean" not in row["files"]):
            continue
        jt.transfer(old, obj / rel, row["files"])
        for f in (meta, log):
            (records / f.name).write_bytes(f.read_bytes())
        used += 1
    print("Matching warm inputs", used, flush=True)
    opts = SimpleNamespace(work=out, bin=args.bin, packages=args.packages, jobs=2)
    cc.build(opts, dict(roots=plan["roots"], files=[]), pins, source, graph, settings)
    if order is None:
        files = {n: cc.products(obj / ch.file_for(n)) for n in graph}
        _, expected = pl.fingerprint(data, files)
        need(identity == expected, "plane environment")
        for n, raw in source.items():
            need((obj / ch.file_for(n)).read_bytes() == raw, n)
        pin = pl.PIN
    else:
        jt.read_candidates(order, out, source, graph, settings, identity)
        pin = jt.PIN
    need({f.relative_to(obj) for f in obj.rglob("*.olean")} ==
         {ch.file_for(n).with_suffix(".olean") for n in source}, "unknown object")
    summary = ch.loads(out / "Report/Summary.json")
    need(summary["results"][plan["roots"][0]] == pin, "recursive product")
    print("Verified", args.part, len(source), pin, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part", required=True, choices=["places", "plane"])
    for arg in ("base", "packages", "bin"):
        p.add_argument("--" + arg, type=Path)
    p.add_argument("--imports", action="store_true")
    args = p.parse_args()
    data, order = inputs(args.part)
    if args.imports:
        for n in sorted(data[4]):
            if n.startswith("Mathlib."):
                need(all(k.isidentifier() for k in n.split(".")), n)
                print(n)
    elif args.base:
        need(all(q.is_absolute() for q in (args.base, args.packages, args.bin)), "absolute paths")
        prepare(args, data, order)
    else:
        print(args.part, len(data[2]), data[0]["roots"])


if __name__ == "__main__":
    main()
