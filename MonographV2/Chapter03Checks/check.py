"""Incremental Lean checks for Chapter 3 candidates, separate from accepted proofs."""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "Chapter03"))
import replay as chapter

FILETYPES = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
LIBRARIES = {"TiedBigJobs", "Finite", "FiniteJobs", "WideJobs", "LargeJobs", "Short193"}
FLAGS = chapter.FLAGS
require = chapter.require


def canon(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, indent=1) + "\n").encode()


def file_hash(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(p, data):
    tmp = p.with_suffix(p.suffix + ".pending")
    tmp.write_bytes(data)
    tmp.replace(p)


def archived(name, spec):
    where, endings, digest = spec
    require(where in LIBRARIES and endings in (0, 1, 2), name)
    raw = chapter.normalized(HERE.parent / where / "Lean" / chapter.file_for(name))
    if endings:
        require(raw.endswith(b"\n"), "source ending")
        raw = raw.replace(b"\n", b"\r\n") if endings == 1 else raw[:-1] + b"\r\n"
    require(chapter.digest(raw) == digest, "original source " + name)
    return raw


def legacy_flags(repo, module, info):
    """Use the declaration syntax of the exact pinned dependency, with kernel trust zero."""
    if info["root"] != "legacy":
        return FLAGS
    home = repo / "Monograph/Legacy4371"
    require(module.startswith("MatrixCertificates."), "unrecognized legacy module")
    require(chapter.digest(chapter.normalized(home / "lakefile.toml")) ==
            "5bad4b9888452e6d9d671e1ea7a928d256b19f33acd3d37642004c2d85faf0bf",
            "legacy compiler configuration")
    raw = chapter.normalized(home / "AUDIT.json")
    require(chapter.digest(raw) == "5b6e4fc8b182ed4b970b6568aefeae8a5ea7a50f28c3a9eb2ab0e1c4036d3e89",
            "legacy audit")
    audit = json.loads(raw)
    require(audit["lean"] == chapter.LEAN and audit["mathlib"] == chapter.MATHLIB and audit["trust"] == 0
            and set(audit["axioms"]) <= chapter.ALLOWED and module in audit["replayed"]
            and audit["sha256"][chapter.file_for(module).as_posix()] == info["compiled_source"],
            "legacy source or proof configuration " + module)
    return ["-j1", "--trust=0", "-DwarningAsError=true", "-R", "."]


def inputs(group):
    plan = chapter.loads(HERE / (group + ".json"))
    index = chapter.loads(HERE.parent / "Chapter03/Evidence/manifest.json")
    require(index["lean"] == chapter.LEAN and index["mathlib"] == chapter.MATHLIB, "chapter pins")
    require(index["flags"] == FLAGS and not set(plan["files"]).intersection(plan["library"]),
            "inconsistent plan")
    source, graph, external, settings = {}, {}, set(), {}

    def visit(m):
        if m in source:
            return
        rel = chapter.file_for(m)
        settings[m] = FLAGS
        if m in plan["files"]:
            raw = (HERE / "Source" / rel).read_bytes()
            require(chapter.digest(raw) == plan["files"][m], "candidate " + m)
        elif m in plan["library"]:
            raw = archived(m, plan["library"][m])
        else:
            raw = chapter.source(ROOT, m, index["modules"][m])
            settings[m] = legacy_flags(ROOT, m, index["modules"][m])
        text = raw.decode("utf8")
        require(not re.search(r"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|\b(?:native_decide|sorryAx)\b",
                              text), "unsupported input " + m)
        source[m] = raw
        graph[m] = []
        for dep in dict.fromkeys(chapter.IMPORT.findall(text)):
            if dep.partition(".")[0] in chapter.EXTERNAL:
                require(all(x.isidentifier() for x in dep.split(".")), "external module")
                external.add(dep)
            else:
                graph[m].append(dep)
                visit(dep)

    for root in plan["roots"]:
        visit(root)
    list(TopologicalSorter(graph).static_order())
    require(set(plan["files"]).union(plan["library"]) <= set(graph), "unused source")
    return plan, index["pins"], source, graph, sorted(external), settings


def environment(bin_dir, packages, obj, pins):
    require(sys.platform == "linux", "native Linux compiler required")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env.update(LEAN_SYSROOT=str(bin_dir.parent), LEAN_NUM_THREADS="1")
    paths = [obj]
    for name, revision in pins.items():
        folder = packages / name
        require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=folder,
                                        text=True).strip() == revision, name)
        require(not subprocess.check_output(["git", "status", "--porcelain", "-uno"],
                                            cwd=folder).strip(), "changed package " + name)
        lib = folder / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    version = subprocess.check_output([bin_dir / "lean", "--version"], env=env, text=True).strip()
    require(chapter.LEAN in version and "4.37.1," in version, version)
    return env, dict(lean=version, compiler=file_hash(bin_dir / "lean"), pins=pins, flags=FLAGS)


def products(file):
    return {e: file_hash(file.with_suffix(e)) for e in FILETYPES if file.with_suffix(e).is_file()}


def build(args, plan, pins, source, graph, settings):
    work = args.work.resolve()
    require(not work.is_relative_to(ROOT), "keep output outside the checkout")
    obj, logs = work / "Objects", work / "Records"
    for p in (obj, logs):
        p.mkdir(parents=True, exist_ok=True)
    env, identity = environment(args.bin, args.packages, obj, pins)
    print("Building", len(graph), "modules from", identity["lean"], flush=True)
    result = {}
    failed, blocked, changed = set(), set(), set()
    for m, raw in source.items():
        src = obj / chapter.file_for(m)
        src.parent.mkdir(exist_ok=True, parents=True)
        if not src.is_file() or src.read_bytes() != raw:
            save(src, raw)

    def check(m):
        relative = chapter.file_for(m)
        p = obj / relative
        log, meta = logs / (m + ".log"), logs / (m + ".json")
        goal = dict(input=chapter.digest(source[m]), environment=chapter.digest(canon(identity)),
                    imports={n: result[n] for n in graph[m]})
        flags = settings[m]
        if flags != FLAGS:
            goal["legacy_flags"] = flags
        if meta.is_file() and log.is_file():
            old = chapter.loads(meta)
            if (old["goal"] == goal and old["exit"] == 0 and old["log"] == file_hash(log)
                    and ".olean" in old["files"] and products(p) == old["files"]):
                return old, False
        for e in FILETYPES:
            p.with_suffix(e).unlink(missing_ok=True)
        start = time.monotonic()
        cmd = [str(args.bin / "lean"), *flags, "-o", str(relative.with_suffix(".olean")), str(relative)]
        print("checking", m, flush=True)
        try:
            run = subprocess.run(cmd, cwd=obj, env=env, stdin=subprocess.DEVNULL, timeout=1200,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            code, out = run.returncode, run.stdout
        except subprocess.TimeoutExpired as exc:
            code, out = 124, (exc.stdout or b"") + b"\nTimed out\n"
        elapsed = round(time.monotonic() - start, 2)
        require(file_hash(p) == goal["input"], "source changed at " + m)
        files = products(p)
        if code == 0:
            require(".olean" in files and not re.search(rb"\b(?:sorryAx|panic)\b", out, re.I), m)
        save(log, out)
        row = dict(goal=goal, module=m, files=files, command=cmd, log=file_hash(log),
                   elapsed=elapsed, exit=code)
        save(meta, canon(row))
        return row, True

    ready, running = [], {}
    schedule = TopologicalSorter(graph)
    schedule.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while schedule.is_active():
            ready.extend(reversed(schedule.get_ready()))
            while ready and len(running) < args.jobs:
                m = ready.pop()
                if not all(n in result for n in graph[m]):
                    blocked.add(m)
                    schedule.done(m)
                    continue
                running[pool.submit(check, m)] = m
            if not running:
                continue
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                m = running.pop(task)
                row, fresh = task.result()
                if fresh:
                    changed.add(m)
                if row["exit"]:
                    failed.add(m)
                    print("failed", m, row["exit"], flush=True)
                    text = (logs / (m + ".log")).read_text(encoding="utf8", errors="replace")
                    for line in text.splitlines()[:15]:
                        print("diagnostic", line[:200], flush=True)
                else:
                    result[m] = chapter.digest(canon([row["goal"], row["files"]]))
                    if fresh or len(result) % 25 == 0:
                        print("checked", len(result), m, row["elapsed"], flush=True)
                schedule.done(m)

    require(len(result) + len(failed) + len(blocked) == len(graph), "missing modules")
    summary = dict(environment=identity, revision=os.environ.get("GITHUB_SHA"),
                   roots=plan["roots"], results=result, changed=sorted(changed),
                   failed=sorted(failed), blocked=sorted(blocked))
    report = work / "Report"
    report.mkdir(exist_ok=True)
    save(report / "Summary.json", canon(summary))
    for m in sorted(failed | (set(plan["files"]) & result.keys())):
        for e in (".json", ".log"):
            save(report / (m + e), (logs / (m + e)).read_bytes())
    print("Checked", len(result), "failed", len(failed), "blocked", len(blocked), flush=True)
    require(not failed and not blocked, "some candidates require corrections")
    print("STRICT COMPILATION ONLY", plan["roots"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", required=True, choices=["short", "places", "peaks"])
    parser.add_argument("--imports", action="store_true")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    plan, pins, sources, graph, external, settings = inputs(args.group)
    if args.imports:
        for name in external:
            if name.partition(".")[0] == "Mathlib":
                print(name)
        return
    print("Sources", len(graph), "bytes", sum(map(len, sources.values())), "imports", len(external))
    if args.work:
        require(all(p and p.is_absolute() for p in [args.bin, args.packages, args.work]),
                "pass absolute paths")
        build(args, plan, pins, sources, graph, settings)


if __name__ == "__main__":
    main()
