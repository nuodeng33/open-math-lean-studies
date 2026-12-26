"""Verify archived evidence for four chapters. Rebuild only on explicit request."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SC = ROOT / "StructureCompetition/Lean"
BASE = ROOT / "Monograph/Legacy4371"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
PIN = "c32b5c1d05a521c142ce00faac5f22078a8fccc816dede56c2d3f3593dfa62fe"
COUNTS = {1: 13, 2: 230, 7: 147, 8: 293}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTERNAL = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Qq", "Aesop"}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", re.M)
UNSUPPORTED = re.compile(r"\b(?:sorryAx|sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat)\b")


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(buf):
    return hashlib.sha256(buf).hexdigest()


def git_blob(buf):
    return hashlib.sha1(b"blob " + str(len(buf)).encode() + b"\0" + buf).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def raw(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


def hashes(path):
    out = {}
    for line in raw(path).decode().splitlines():
        h, n = line.split(maxsplit=1)
        check(re.fullmatch("[a-f0-9]{64}", h) and n not in out, path)
        check("\\" not in n and ":" not in n and all(p not in ("", ".", "..") for p in n.split("/")), n)
        out[n] = h
    return out


def inventory():
    file = HERE / "FILES.sha256"
    check(digest(raw(file)) == PIN, "edition manifest")
    paths = hashes(file)
    actual = {p.relative_to(HERE).as_posix() for chapter in COUNTS
              for p in (HERE / f"Chapter{chapter:02d}").rglob("*") if p.is_file()}
    check(len(paths) == 670 and set(paths) == actual, "inventory")
    for name, h in paths.items():
        p = HERE / name
        check(p.resolve().is_relative_to(HERE) and not p.is_symlink() and digest(raw(p)) == h, name)


def filename(m):
    parts = m.split(".")
    check(all(p.isidentifier() for p in parts), m)
    return Path(*parts).with_suffix(".lean")


def sources(chapter):
    base = HERE / f"Chapter{chapter:02d}"
    spec = read(base / "sources.json")
    graph, data = {}, {}
    for m, h in spec["modules"].items():
        path = filename(m)
        directory = {"MatrixCertificates": BASE, "StructureCompetition": SC}.get(path.parts[0], base / "src")
        b = raw(directory / path)
        check(digest(b) == h, m + " source")
        text = b.decode()
        code = re.sub(r"(?m)--[^\n]*", "", re.sub(r"(?s)/-.*?-/", "", text))
        check(not UNSUPPORTED.search(code), m + " unsupported proof")
        data[m] = b
        graph[m] = [d for d in IMPORT.findall(text) if d.split(".")[0] not in EXTERNAL]
    seen = set()

    def visit(m):
        if m not in seen:
            check(m in graph, m + " missing import")
            seen.add(m)
            for d in graph[m]:
                visit(d)
    for root in spec["roots"]:
        visit(root)
    check(len(seen) == COUNTS[chapter] and seen == graph.keys(), "reachability")
    return base / "Evidence", data, list(TopologicalSorter(graph).static_order())


def reports(buf):
    text = buf.decode()
    check(not re.search(r"\b(?:(?:error|warning)(?:\([^)]*\))?:|(?:sorryAx|Lean\.ofReduce\w+|PANIC)\b)", text), "diagnostic")
    items = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text)
    check(text.count("depends on axioms:") == len(items), "incomplete axiom report")
    for name, names in items:
        check(set(x.strip() for x in names.split(",") if x.strip()) <= ALLOWED, name)
    return [k for k, v in items]


def module_record(folder, name, buf, kernel):
    job = read(folder / (name + ".json"))
    log = raw(folder / (name + ".log"))
    check(job["exit"] == 0 and job["source"] == digest(buf) and job["log"] == digest(log), name)
    check(re.fullmatch("[a-f0-9]{64}", job["object"]), name)
    if kernel:
        receipt = read(folder / (name + ".kernel.json"))
        replay = raw(folder / (name + ".kernel.log"))
        check(receipt["exit"] == 0 and receipt["object"] == job["object"], name + " object")
        check(receipt["log"] == digest(replay) and replay.decode().splitlines() == ["replaying " + name],
              name + " kernel")
    return reports(log)


def chapter1(e, data):
    original = hashes(e / "CHAPTER1-FINAL.SHA256SUMS")
    names = []
    for m, b in data.items():
        if not m.startswith("MatrixCertificates."):
            check(original[filename(m).as_posix()] == digest(b), m)
            names.extend(module_record(e / "logs", m, b, True))
    check(len(names) == 4 and "MultiplicationBudget.RationalChart.finite_rational_cover_eliminates" in names,
          "normalization and elimination")


def chapter2(e, data):
    original = hashes(e / "SHA256SUMS.txt")
    for m, b in data.items():
        if m != "Ch2AffineStationaryCount":
            check(digest(b) == original["src/" + filename(m).as_posix()], m)
    for name in ("STRICT_COMPILE_LOG.txt", "GATES_234_AUDIT_LOG.txt"):
        check(digest(raw(e / name)) == original[name], name)
    record = read(e / "affine.json")
    check(record["source"] == digest(data["Ch2AffineStationaryCount"]) and record["exit"] == 0, "affine")
    check(set(record["direct_deps"]) == set(IMPORT.findall(data["Ch2AffineStationaryCount"].decode())),
          "affine dependencies")
    log = raw(e / "affine.log").decode()
    check("PASS Ch2AffineStationaryCount" in log and "VERIFIED 69 / 69 FAILED {} BLOCKED []" in log,
          "affine replay")
    log = raw(e / "GATES_234_AUDIT_LOG.txt")
    names = reports(log)
    check("MultiplicationBudget.Ch2SignedEndToEnd.ch2_both_original_rational_samples" in names, "samples")
    check(b"ALL-CONSTANTS AUDIT PASS: 225 total local modules" in log and b"0 unexpected axioms" in log,
          "sample audit")
    for m in ("Ch2Signed3Final", "Ch2Signed4Final", "Ch2SignedEndToEnd"):
        check(f"leanchecker -v {m}: rc=0".encode() in log and f"stdout: replaying {m}".encode() in log, m)


def chapter7(e, data):
    original = hashes(e / "Ch7-Final-SHA256SUMS")
    recovered = new = checked = 0
    names = []
    for m, b in data.items():
        if m == "StructureCompetition.Perturbation":
            continue
        extra = "." not in m
        prefix = "extra/" if extra else "src/"
        check(original[prefix + filename(m).as_posix()] == digest(b), m)
        replay = extra or m.startswith("SignCompetition.ArtificialCurves")
        names += module_record(e / ("extra-logs" if extra else "recovery-logs"), m, b, replay)
        if replay:
            checked += 1
        if extra:
            new += 1
        else:
            recovered += 1
    check((recovered, new, checked) == (141, 5, 8), "chapter 7 receipts")
    check("SignCompetition.Zero.artificial_section74" in names and
          "StructureCompetition.cubic_actual_stable_two" in names, "chapter 7 endpoints")
    pinned = read(e / "external-source-69.json")
    check(len(pinned) == 69, "chapter 7 baseline")
    for item in pinned:
        b = data[item["module"]]
        check(item["sha256"] == digest(b) and item["gitblob"] == git_blob(b), item["module"])


def chapter8(e, data):
    baseline = read(e / "SOURCE-BLOBS.json")
    check(baseline["lean"] == LEAN and baseline["mathlib"] == MATHLIB, "toolchain")
    check(baseline["upstream"] == "007c733a0a9856c7d72ffee72de107f2c1611596", "upstream")
    original = hashes(e / "SHA256SUMS")
    receipts = read(e / "receipts/source-to-object.json")
    check(len(baseline["git_blobs"]) == len(receipts) == len(original) == 293, "ledger")
    for m, b in data.items():
        fn = filename(m).as_posix()
        check(baseline["git_blobs"][fn] == git_blob(b), fn)
        check(receipts[fn]["source_sha256"] == original["src/" + fn] == digest(b), fn)
        check(re.fullmatch("[a-f0-9]{64}", receipts[fn]["object_sha256"]), m)
    independent = hashes(e / "AUDIT.SHA256SUMS")
    for n in ("logs/Audit.log", "replay.log", "exact-pin-check.log", "source/Audit.lean"):
        check(independent[n] == digest(raw(e / n)), n)
    # The independent machine produced its own object digests.
    for m in ("CorrectedChapterEight", "CubicThreshold", "CubicPolicies", "MatrixNormPolicies"):
        log, proof = "logs/" + m + ".log", "logs/" + m + ".sha"
        for n in (log, proof):
            check(independent[n] == digest(raw(e / n)), n)
        rows = hashes(e / proof)
        path = "source/src/" + m + ".lean"
        check(rows[path] == independent[path] == digest(data[m]), m)
        check(rows[log] == independent[log] and re.fullmatch("[a-f0-9]{64}", rows["objects/" + m + ".olean"]), m)
    audit = raw(e / "logs/Audit.log")
    check(audit in raw(e / "replay.log") and len(reports(audit)) == 15, "chapter 8 audit")
    check(sum(read(e / "receipts/upstream-axioms.json").values()) == 1590, "upstream audit counts")


def run(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True)
    text = p.stdout + p.stderr
    check(p.returncode == 0, (cmd, text[-1200:]))
    reports(text)
    return text.decode().strip()


def rebuild(chapter, packages, directory):
    _, data, order = sources(chapter)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    check(LEAN in run(["lean", "--version"], SC, env), "wrong Lean")
    binary = Path(run(["lean", "--print-prefix"], SC, env)) / "bin"
    target = directory / str(chapter)
    target.mkdir()
    dirs = [target]
    packages_info = read(SC / "lake-manifest.json")["packages"]
    pins = {p["name"]: p["rev"] for p in packages_info}
    check(pins["mathlib"] == MATHLIB, "wrong Mathlib")
    for name, rev in pins.items():
        dep = packages / name
        check(run(["git", "rev-parse", "HEAD"], dep, env) == rev, name)
        check(not run(["git", "status", "--porcelain", "-uno"], dep, env), name)
        lib = dep / ".lake/build/lib/lean"
        if lib.is_dir():
            dirs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(map(str, dirs))
    env["LEAN_SYSROOT"] = str(binary.parent)
    flags = ["-j1", "--trust=0", "-DwarningAsError=true", "-DautoImplicit=false",
             "-DrelaxedAutoImplicit=false", "-R", "."]
    for m in order:
        name = filename(m)
        (target / name).parent.mkdir(parents=True, exist_ok=True)
        (target / name).write_bytes(data[m])
        print("Elaborating", m, flush=True)
        run([binary / "lean", *flags, "-o", name.with_suffix(".olean"), name], target, env)
    if chapter == 8:
        (target / "Audit.lean").write_bytes(raw(HERE / "Chapter08/Evidence/source/Audit.lean"))
        log = run([binary / "lean", *flags, "Audit.lean"], target, env)
        check(len(reports(log.encode())) == 15, "fresh audit")
    driver = HERE.parent / "Chapter03/Evidence/ExactReplay.lean"
    check(digest(raw(driver)) == "75211b0b77a953167cb25da51c23599995954ba08a9ffceee1fc7d10fe7e6a70",
          "replay driver")
    for m in order:
        print("Replaying", m, flush=True)
        e = dict(env, BOOK_REPLAY_MODULE=m, BOOK_REPLAY_OLEAN=str(target / filename(m).with_suffix(".olean")))
        text = run([binary / "lean", *flags[:-2], driver], target, e)
        check(text == "replaying " + m, m + " kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", choices=COUNTS, type=int, help="Rebuild a selected source graph in isolation")
    parser.add_argument("--packages", type=Path, default=SC / ".lake/packages")
    opts = parser.parse_args()
    inventory()
    for chapter, check_graph in [(1, chapter1), (2, chapter2), (7, chapter7), (8, chapter8)]:
        folder, data, order = sources(chapter)
        check_graph(folder, data)
        print(f"Chapter {chapter}: {len(order)} reachable sources and saved evidence verified.")
    if opts.build:
        with tempfile.TemporaryDirectory(prefix="monograph-archive-") as d:
            rebuild(opts.build, opts.packages.resolve(), Path(d).resolve())
        print("Fresh rebuild and kernel replay passed.")
    else:
        print("Archive checks only. No Lean invocation.")


if __name__ == "__main__":
    main()
