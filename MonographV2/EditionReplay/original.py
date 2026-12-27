"""Fresh builds and complete kernel replays of the five first-edition source graphs."""
from __future__ import annotations
import argparse
from graphlib import TopologicalSorter
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MONO = HERE.parent
sys.path[:0] = [str(MONO / k) for k in ("Chapter03Checks", "LargeJobs", "PlaneKernel")]
import check as cc
import jobs as stock
import plane_replay as kernel

spec = importlib.util.spec_from_file_location("originals", MONO / "EditionOne/replay.py")
ed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ed)
need, sha = cc.require, ed.digest
FLAGS = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-R", "."]


def inputs(k, *, verify_parent=True):
    ed.inventory()
    folder, sources, order = ed.sources(k)
    if verify_parent:
        getattr(ed, "chapter" + str(k))(folder, sources)
    graph, external = {}, set()
    for n, b in sources.items():
        imported = set(ed.IMPORT.findall(b.decode()))
        need(imported == set(cc.chapter.IMPORT.findall(b.decode())), n + " import syntax")
        graph[n] = sorted(imported.intersection(sources))
        external.update(imported - sources.keys())
    need(set(TopologicalSorter(graph).static_order()) == set(order), "source graph")
    need(all(n.split(".")[0] in ed.EXTERNAL and all(x.isidentifier() for x in n.split("."))
             for n in external), "external libraries")
    pins = {p["name"]: p["rev"] for p in ed.read(ed.SC / "lake-manifest.json")["packages"]}
    need(pins["mathlib"] == ed.MATHLIB and FLAGS == cc.FLAGS, "library versions or flags")
    identity = dict(lean=kernel.VERSION, compiler=kernel.LEAN, pins=pins, flags=FLAGS)
    extra = ed.raw(folder / "source/Audit.lean") if k == 8 else None
    roots = ed.read(folder.parent / "sources.json")["roots"]
    return k, sources, graph, order, sorted(external), identity, extra, roots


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


def args_for(n):
    path = ed.filename(n)
    return ["lean", *FLAGS, "-o", path.with_suffix(".olean").as_posix(), path.as_posix()]


def verify(data, report):
    k, sources, graph, order, _, identity, extra, roots = data
    need(set(report) == {"chapter", "identity", "checker", "sources", "products", "strict", "audits",
                         "kernel", "roots", "extra"}, "receipt schema")
    need(report["chapter"] == k and report["identity"] == identity and report["checker"] == kernel.CHECKER,
         "receipt environment")
    need(report["roots"] == roots and report["sources"] == {n: sha(b) for n, b in sources.items()},
         "actual sources and entry points")
    need(set(report["strict"]) == set(report["products"]) == set(sources), "build inventory")
    observed, rows = set(), {}
    for n in order:
        outputs = report["products"][n]
        need(".olean" in outputs and set(outputs) <= set(cc.FILETYPES) and
             all(re.fullmatch("[0-9a-f]{64}", h) for h in outputs.values()), n + " products")
        out = kernel.check_run(report["strict"][n], args_for(n))
        names = ed.reports(out.encode())
        if (k == 9 and n in ("Chapter9", "Chapter9New")) or n == "AllEndpointAudit":
            need(names == re.findall(r"^#print axioms (\S+)\s*$", sources[n].decode(), re.M), n + " probes")
        observed.update(names)
    if extra is not None:
        text = kernel.check_run(report["extra"], ["lean", *FLAGS, "Audit.lean"])
        more = ed.reports(text.encode())
        need(len(more) == 15 and more == re.findall(r"^#print axioms (\S+)\s*$", extra.decode(), re.M),
             "matrix probes")
        observed.update(more)
    else:
        need(report["extra"] is None, "unexpected probes")
    batches = list(kernel.groups(order))
    need(len(report["audits"]) == len(report["kernel"]) == len(batches), "batch count")
    for j, (targets, names) in enumerate(batches):
        entry = report["audits"][j]
        need(set(entry) == {"input", "run"} and entry["input"] == sha(probe(names)), "audit source")
        out = kernel.check_run(entry["run"], ["lean", *FLAGS, f"Inspect{j:03d}.lean"])
        need(not rows.keys() & set(names), "repeated batch")
        rows.update(parse_audit(out, names))
        log = kernel.check_run(report["kernel"][j], ["leanchecker", "-v", *targets])
        stock.check_kernel(log, names)
    need(set(rows) == set(order) and len(rows) == ed.COUNTS[k], "full closure")
    return dict(chapter=k, modules=len(rows), named=len(observed), batches=len(batches), roots=roots,
                declarations=sum(x for x, _ in rows.values()), theorems=sum(y for _, y in rows.values()))


def build(args, data):
    k, sources, graph, order, _, expected, extra, roots = data
    obj = args.work / "Objects"
    records = args.work / "Records"
    logs = args.work / "Report"
    cc.build(args, {"roots": roots, "files": []}, expected["pins"], sources, graph, {n: FLAGS for n in order})
    env, identity = cc.environment(args.bin, args.packages, obj, expected["pins"])
    checker = cc.file_hash(args.bin / "leanchecker")
    need(identity == expected and checker == kernel.CHECKER, "Lean executables")
    strict, products, refs = {}, {}, {}
    for n in order:
        path = obj / ed.filename(n)
        info = cc.chapter.loads(records / (n + ".json"))
        raw = (records / (n + ".log")).read_bytes()
        cmd = args_for(n)
        goal = dict(input=sha(sources[n]), environment=sha(cc.canon(identity)),
                    imports={name: refs[name] for name in graph[n]})
        need(info["goal"] == goal and info["exit"] == 0 and info["module"] == n and
             info["command"] == [str(args.bin / "lean"), *cmd[1:]], n + " strict command")
        products[n] = cc.products(path)
        need(products[n] == info["files"] and ".olean" in products[n] and
             sha(raw) == info["log"] and path.read_bytes() == sources[n], n + " strict output")
        strict[n] = dict(command=cmd, exit=info["exit"], text=raw.decode(), seconds=info["elapsed"])
        refs[n] = sha(cc.canon([goal, products[n]]))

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

    audits, kernels = [], []
    additional = inspect("Audit.lean", extra) if extra is not None else None
    for i, (targets, names) in enumerate(kernel.groups(order)):
        b = probe(names)
        inspection = inspect(f"Inspect{i:03d}.lean", b)
        parse_audit(inspection["text"], names)
        audits.append(dict(input=sha(b), run=inspection))
        run = execute(["leanchecker", "-v", *targets])
        stock.check_kernel(run["text"], names)
        kernels.append(run)
    need({p.relative_to(obj) for p in obj.rglob("*.olean")} ==
         {ed.filename(n).with_suffix(".olean") for n in sources}, "unexpected compiled module")
    for n in sources:
        p = obj / ed.filename(n)
        need(p.read_bytes() == sources[n] and cc.products(p) == products[n], "modified " + n)
    report = dict(identity=identity, chapter=k, checker=checker, sources={n: sha(s) for n, s in sources.items()},
                  products=products, roots=roots, strict=strict, audits=audits, kernel=kernels, extra=additional)
    raw = stock.encode(report)
    done = verify(data, stock.unpack(raw))
    done.update(sha256=sha(raw))
    cc.save(logs / "Receipt.b64", raw)
    cc.save(logs / "Accepted.json", cc.canon(done))
    print("VERIFIED", done, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chapter", type=int, required=True, choices=ed.COUNTS)
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--sha")
    args = parser.parse_args()
    data = inputs(args.chapter, verify_parent=not args.imports)
    if args.imports:
        print(*[n for n in data[4] if n.startswith("Mathlib.")], sep="\n")
    elif args.verify:
        raw = args.verify.read_bytes()
        need(sha(raw) == args.sha, "receipt digest")
        print(verify(data, stock.unpack(raw)))
    elif args.work:
        need(all(p and p.is_absolute() for p in [args.work, args.bin, args.packages]), "paths")
        need(not args.work.exists() and not args.work.resolve().is_relative_to(MONO.parent), "new work area")
        build(args, data)
    else:
        print("Source graph", args.chapter, len(data[1]), len(list(kernel.groups(data[3]))), "batches")


if __name__ == "__main__":
    main()
