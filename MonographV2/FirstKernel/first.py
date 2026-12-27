"""Replay completed first-pencil imports, keeping the original compiler and product hashes."""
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
ROOT = HERE.parent.parent
sys.path[:0] = [str(HERE.parent / n) for n in ("PlaneKernel", "PoleChecks")]
import plane_replay as pl
import poles

cc, ch, stock = poles.cc, poles.ch, pl.stock
need, sha, canon = ch.require, ch.digest, cc.canon
PIN = "f5d11414e4bdb5c63401281f1c463d9aec303f6eba8048964b481e2de4171087"
BASE = "0ee641f251aa5fb1099278a6398922b948b57fa1"
PARTS = ("left", "right", "even", "odd")


def partition(names):
    dense = [n for n in names if n.startswith("FirstPeakOcticMidDense")]
    regular = sorted(set(names) - set(dense))
    need(len(regular) == 655 and len(dense) == 101 and len(names) == 756, "group sizes")
    return dict(left=regular[:328], right=regular[328:], even=dense[::2], odd=dense[1::2])


def inputs():
    p = HERE / "Selection.json"
    need(cc.file_hash(p) == PIN, "selection digest")
    data = ch.loads(p)
    ready, imports = data["ready"], data["imports"]
    need(ready == sorted(set(ready)) and len(imports) == 1615, "module inventory")
    _, pins, src, graph, libs, settings = poles.inputs()
    order = list(TopologicalSorter(graph).static_order())

    def close(names):
        seen = set(names)
        for n in reversed(order):
            if n in seen:
                seen.update(graph[n])
        need(seen <= src.keys(), "unresolved input")
        return [m for m in order if m in seen]

    need(set(close(ready)) == set(imports), "dependency closure")
    groups = partition(ready)
    scopes = {k: close(targets) for k, targets in groups.items()}
    return pins, src, graph, settings, libs, imports, groups, scopes


def settings_for(pins):
    return dict(lean=pl.VERSION, compiler=pl.LEAN, pins=pins, flags=cc.FLAGS)


def schedule(data, part):
    for targets, _ in pl.groups(data[6][part]):
        step = 7 if part in ("even", "odd") else 28
        for i in range(0, len(targets), step):
            yield targets[i:i+step]


def expand(scope, names):
    return {k for k in scope if any(k == m or k.startswith(m + ".") for m in names)}


def check_table(data, part, table):
    pins, src, graph, settings, _, imports, _, scopes = data
    need(set(scopes[part]) == set(table), "object list")
    env_hash = sha(canon(settings_for(pins)))
    for name in scopes[part]:
        products = table[name]
        need(".olean" in products and set(products) <= set(cc.FILETYPES) and
             all(re.fullmatch("[0-9a-f]{64}", v) for v in products.values()), name + " outputs")
        goal = dict(input=sha(src[name]), environment=env_hash, imports={d: imports[d] for d in graph[name]})
        if settings[name] != cc.FLAGS:
            goal["legacy_flags"] = settings[name]
        need(sha(canon([goal, products])) == imports[name], name + " input or product changed")


def verify(data, part, report):
    need(set(report) == {"selection", "base", "part", "identity", "checker", "files", "kernel"},
         "record fields")
    need(report["selection"] == PIN and report["base"] == BASE and report["part"] == part, "part")
    need(report["identity"] == settings_for(data[0]) and report["checker"] == pl.CHECKER, "environment")
    check_table(data, part, report["files"])
    replayed = set()
    for item in report["kernel"]:
        cmd = item["command"]
        need(cmd[:2] == ["leanchecker", "-v"] and len(cmd) > 2 and len(cmd) == len(set(cmd)), "arguments")
        targets = cmd[2:]
        need(set(targets) <= set(data[6][part]), "unexpected target")
        expanded = expand(data[7][part], targets)
        need(not (expanded & replayed), "repeated replay")
        stock.check_kernel(pl.check_run(item, cmd), expanded)
        replayed.update(expanded)
    need(set(data[6][part]) <= replayed, "incomplete stock replay")
    return dict(part=part, modules=len(data[7][part]), targets=len(data[6][part]),
                replayed=len(replayed), batches=len(report["kernel"]))


def build(data, args):
    pins, src, graph, flags, _, imports, grouped, scopes = data
    work, part = args.work, args.part
    scope = scopes[part]
    need(not work.resolve().is_relative_to(ROOT), "separate work area")
    subset = {n: src[n] for n in scope}
    cc.build(args, dict(roots=grouped[part], files=[]), pins, subset, {n: graph[n] for n in scope}, flags)
    hashes = ch.loads(work / "Report/Summary.json")["results"]
    need(hashes == {n: imports[n] for n in scope}, "reviewed products")
    obj, logs = work / "Selected", work / "Results"
    for d in obj, logs:
        d.mkdir(exist_ok=False)
    for n in scope:
        rel = ch.file_for(n)
        (obj / rel).parent.mkdir(exist_ok=True, parents=True)
        for ext in (".lean", *cc.FILETYPES):
            p = (work / "Objects" / rel).with_suffix(ext)
            if p.is_file():
                need(not p.is_symlink(), "file type")
                os.link(p, (obj / rel).with_suffix(ext))
    env, identity = cc.environment(args.bin, args.packages, obj, pins)
    need(identity == settings_for(pins) and cc.file_hash(args.bin / "leanchecker") == pl.CHECKER,
         "compiler and stock checker")
    files = {n: cc.products(obj / ch.file_for(n)) for n in scope}
    check_table(data, part, files)
    records = []

    def replay(names):
        cmd = ["leanchecker", "-v", *names]
        start = time.monotonic()
        try:
            r = subprocess.run([args.bin / "leanchecker", *cmd[1:]], cwd=obj, env=env,
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=1500)
            record = dict(command=cmd, text=r.stdout.decode(), seconds=round(time.monotonic()-start, 3),
                          exit=r.returncode)
            if r.returncode:
                print("checker", names, record["text"][-900:], flush=True)
            stock.check_kernel(pl.check_run(record, cmd), expand(scope, names))
        except (ValueError, subprocess.TimeoutExpired):
            if len(names) <= 1:
                raise
            k = len(names) // 2
            replay(names[:k])
            replay(names[k:])
            return
        records.append(record)
        cc.save(logs / "Kernel.json", canon(records))
        print("Batch", len(records), names[0], record["seconds"], flush=True)

    for names in schedule(data, part):
        replay(names)
    need({p.relative_to(obj) for p in obj.rglob("*.olean")} ==
         {ch.file_for(n).with_suffix(".olean") for n in scope}, "foreign objects")
    for n in scope:
        p = obj / ch.file_for(n)
        need(p.read_bytes() == src[n] and cc.products(p) == files[n], "modified " + n)
    raw = stock.encode(dict(part=part, identity=identity, checker=pl.CHECKER, files=files, kernel=records,
                            base=BASE, selection=PIN))
    done = verify(data, part, stock.unpack(raw))
    done.update(sha256=sha(raw))
    cc.save(logs / "Receipt.b64", raw)
    cc.save(logs / "Accepted.json", canon(done))
    print("Checked", done, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--part", choices=PARTS)
    for arg in ("work", "bin", "packages", "verify"):
        p.add_argument("--" + arg, type=Path)
    p.add_argument("--sha")
    p.add_argument("--jobs", default=1, type=int, choices=(1, 2))
    p.add_argument("--imports", action="store_true")
    args = p.parse_args()
    data = inputs()
    if args.imports:
        for name in data[4]:
            if name.startswith("Mathlib."):
                print(name)
    elif args.verify:
        raw = args.verify.read_bytes()
        need(args.part and sha(raw) == args.sha, "receipt digest")
        print(verify(data, args.part, stock.unpack(raw)))
    elif args.work:
        need(args.part and all(d.is_absolute() for d in (args.work, args.bin, args.packages)), "paths")
        build(data, args)
    else:
        for part in PARTS:
            batches = list(schedule(data, part))
            selected = [n for g in batches for n in expand(data[7][part], g)]
            need(set(data[6][part]) <= set(selected) and len(selected) == len(set(selected)), "schedule")
            print(part, len(data[6][part]), len(data[7][part]), len(batches))


if __name__ == "__main__":
    main()
