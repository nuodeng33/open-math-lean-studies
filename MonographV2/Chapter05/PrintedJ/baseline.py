"""Read a printed determinant certificate or replay its original dependencies."""
from pathlib import Path
import argparse
import base64
import os
import sys
import zlib
import jobs

ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "Receipts"
DRIVER = "a4a5f94b603ab4e610fb6736d1629cf5071e1e6e275b58d04332007bd0f29330"
SOURCE_MANIFEST = "5f431bfadc2ad0d418bafa05e66ea828b6a76e2f2182c69624068a2929da8ee5"
check, digest, parse, packed = jobs.check, jobs.digest, jobs.parse, jobs.packed


def transfer(data, tag, plan):
    raw = b"".join(data.split())
    dec = zlib.decompressobj()
    obj = dec.decompress(base64.b64decode(raw, validate=True), 50 << 20)
    check(dec.eof and not dec.unused_data and not dec.unconsumed_tail, "compressed packet")
    payload = parse(obj)
    rec = payload["receipt"]
    logs = {k: v.encode() for k, v in payload["logs"].items()}
    check(rec["driver"] == DRIVER, "build driver")
    jobs.verify(tag, plan, rec, logs)
    return rec, logs


def base_table(plan, record):
    names = plan["cases"][record["case"]]["base"]
    check(len(names) == len(set(names)) == 95, "base inventory")
    return {n: record["objects"][n] for n in names}


def common_sources(plan, record):
    root = ROOT.parent / "PrintedShort"
    raw = (root / "manifest.json").read_bytes()
    check(digest(raw) == SOURCE_MANIFEST, "first closure")
    ref = parse(raw)["modules"]
    table = base_table(plan, record)
    same = set()
    for n, obj in table.items():
        r = ref[n]
        check(r["source_sha256"] == obj["source"] == digest((root / r["source"]).read_bytes()),
              "source link " + n)
        if r["object_sha256"] == obj["object"]:
            same.add(n)
    return same


def same_closure(table, previous):
    for name in set(table) & set(previous):
        check(table[name] == previous[name], "conflicting import " + name)


def saved_proofs():
    plan = jobs.inventory()
    index = parse((PROOFS / "index.json").read_bytes())
    check(index and set(index) <= {"1", "6"}, "case index")
    objects = {}
    builds = {}
    for tag, info in sorted(index.items()):
        jobs.layout(tag, plan)
        raw = (PROOFS / ("R" + tag + ".b64")).read_bytes()
        check(digest(raw) == info["packet"], "packet " + tag)
        rec, logs = transfer(raw, tag, plan)
        check(digest(packed(rec)) == info["receipt"], "receipt " + tag)
        same = common_sources(plan, rec)
        same_closure(rec["objects"], objects)
        objects.update(rec["objects"])
        builds[tag] = rec
        row = plan["cases"][tag]
        print(f"Row {tag} has dimension {row['size']} and residue {row['determinant']} modulo 1009.")
        print(f"Verified {len(logs)} logs and {len(rec['replayed'])} kernel replays. "
              f"Of 95 common source files, {len(same)} also match the earlier object hashes.")
    return plan, builds


def validate_replay(report, plan, rec):
    table = base_table(plan, rec)
    check(report["objects"] == digest(packed(table)), "base object digest")
    check(report["plan"] == jobs.PIN and report["driver"] == DRIVER, "version pin")
    check(report["dependencies"] == plan["dependencies"], "package pins")
    check(jobs.LEAN in report["lean"] and "4.37.1" in report["lean"], "Lean pin")
    check(report["root"] == digest(packed(rec)), "parent build")
    coverage = set()
    for batch in report["batches"]:
        raw = batch["log"].encode()
        check(digest(raw) == batch["sha256"] and batch["exit"] == 0, "kernel exit")
        args = batch["scope"]
        check(args and len(args) == len(set(args)), "kernel scope")
        group = {m for m in table if any(m == a or m.startswith(a + ".") for a in args)}
        check(group and not coverage.intersection(group), "overlapping group")
        check(all(any(m == a or m.startswith(a + ".") for m in group) for a in args), "extra scope")
        check(sorted(raw.decode().splitlines()) == sorted("replaying " + m for m in group),
              "replay transcript")
        coverage.update(group)
    check(coverage == set(table), "base replay coverage")
    return table


def build(tag, out, bindir, packages, result, single):
    check(sys.platform == "linux", "Linux build")
    check(not result.exists(), "fresh result")
    plan = jobs.inventory()
    files, _ = jobs.layout(tag, plan)
    rec, _ = transfer((out / "receipt.b64").read_bytes(), tag, plan)
    check(packed(rec) == (out / "verified.json").read_bytes(), "unmodified parent record")
    obj = out / "objects"
    table = base_table(plan, rec)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(bindir.parent))
    for key in ("LEAN_SRC_PATH", "LEAN_PATH"):
        env.pop(key, None)
    libs = [obj]
    for name, rev in plan["dependencies"].items():
        d = packages / name
        tip = jobs.execute(["git", "rev-parse", "HEAD"], d, env)[0].strip().decode()
        dirty = jobs.execute(["git", "status", "--porcelain", "-uno"], d, env)[0].strip()
        check(tip == rev and not dirty, name)
        lib = d / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    ver = jobs.execute([bindir / "lean", "--version"], obj, env)[0].decode().strip()
    check(ver == rec["version"], "same toolchain")

    def freeze():
        for m, ref in rec["objects"].items():
            f = jobs.path(m)
            check((out / "src" / f).read_bytes() == files[m], m + " source")
            o = obj / f.with_suffix(".olean")
            check(digest(o.read_bytes()) == ref["object"], m + " object")
            check(digest(packed(jobs.artifacts(o))) == ref["artifacts"], m + " artifacts")

    freeze()
    groups = [[m] for m in table] if single else [[a] for a in sorted({m.split(".")[0] for m in table})]
    batches = []
    for scope in groups:
        output, stats = jobs.execute([bindir / "leanchecker", "-v", *scope], obj, env)
        batches.append(dict(scope=scope, log=output.decode(), **stats))
        print(*scope, len(output.splitlines()), stats["seconds"], flush=True)
    freeze()
    report = dict(lean=ver, dependencies=plan["dependencies"], plan=jobs.PIN, driver=DRIVER,
                  root=digest(packed(rec)), objects=digest(packed(table)), batches=batches)
    validate_replay(report, plan, rec)
    result.write_bytes(packed(report))
    b64 = base64.b64encode(zlib.compress(packed(report), 9))
    print("Baseline", tag, digest(packed(report)), "modules", len(table), "encoded", len(b64))
    print("BASE" + tag + "=" + b64.decode())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--case", choices=("1", "6"))
    ap.add_argument("--output", type=Path, help="existing build directory produced by jobs.py")
    ap.add_argument("--bin", type=Path)
    ap.add_argument("--packages", type=Path)
    ap.add_argument("--result", type=Path, help="absent JSON file for the base replay")
    ap.add_argument("--single", action="store_true", help="replay one base module at a time")
    args = ap.parse_args()
    if args.output:
        check(args.case and args.bin and args.packages and args.result, "build arguments")
        build(args.case, args.output.resolve(), args.bin.resolve(), args.packages.resolve(),
              args.result.resolve(), args.single)
    else:
        check(not any(vars(args).values()), "incomplete build arguments")
        saved_proofs()
        print("Checked the saved determinant records. No Lean invocation.")


if __name__ == "__main__":
    main()
