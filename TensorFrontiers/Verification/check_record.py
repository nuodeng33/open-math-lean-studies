#!/usr/bin/env python3
"""Check the source and log inventory. Use verify.py --fresh for the actual proofs."""

import hashlib
import importlib.util
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "TensorFrontiers" / "Lean"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def read(name):
    return (HERE / name).read_text(encoding="utf-8")


def validate():
    manifest = {}
    for line in read("sources.sha256").splitlines():
        digest, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        require(ROOT in p.parents and p not in manifest, f"invalid path {name}")
        data = p.read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(data).hexdigest() == digest, f"source changed {name}")
        manifest[p] = digest

    package = LEAN / "verify.py"
    require(package in manifest, "missing verifier record")
    spec = importlib.util.spec_from_file_location("tf_verify", package)
    verify = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verify)
    graph = verify.graph()
    files = {verify.source(m) for m in graph} | {LEAN / "Audit.lean"}
    if hasattr(verify, "examples"):
        files.add(LEAN / "Query.lean")
    require(files == {p for p in manifest if p.suffix == ".lean"}, "Lean inventory")

    log = read("build.txt")
    require("Compiler options " + " ".join(verify.FLAGS) in log, "compiler flags")
    rows = re.findall(r"^\S+\s+0\s+\d+\.\d+\s+(\S+)\s+([0-9a-f]{64})$", log, re.M)
    require([name for name, _ in rows] == list(graph), "build order or exit status")
    hashes = {}
    for name, recorded in rows:
        text = verify.source(name).read_text(encoding="utf-8")
        deps = " ".join(hashes[x] for x in graph[name])
        hashes[name] = hashlib.sha256((text + "\n" + deps).encode("utf-8")).hexdigest()
        require(hashes[name] == recorded, f"dependency digest {name}")

    audit = read("axioms.txt")
    require(sorted(re.findall(r"^MODULE (\S+)$", audit, re.M)) == sorted(graph), "audit coverage")
    verdict = rf"^PASS {len(graph)} modules, [1-9]\d* declarations, [1-9]\d* theorem constants$"
    require(re.search(verdict, audit, re.M), "audit verdict")
    source = (LEAN / "Audit.lean").read_text(encoding="utf-8")
    expect = re.findall(r"^#print axioms (\S+)$", source, re.M)
    endpoints = re.findall(r"^'([^']+)' depends on axioms: \[([^]]+)\]$", audit, re.M)
    require(expect and sorted(expect) == sorted(x for x, _ in endpoints), "axiom endpoints")
    for name, axioms in endpoints:
        require(set(axioms.split(", ")) <= ALLOWED, f"unapproved dependency {name}")
    expected = []
    for name, body in re.findall(r"\(\x60\x60([\w.]+), \[([^\]]+)\]\)", source):
        expected.extend((name, dep) for dep in re.findall(r"\x60\x60([\w.]+)", body))
    paths = re.findall(r"^PROOF (\S+) -> (\S+)$", audit, re.M)
    require(expected and sorted(expected) == sorted(paths), "proof path inventory")

    replay = read("replay.txt")
    require(sorted(re.findall(r"^replaying (\S+)$", replay, re.M)) == sorted(graph),
            "module replay coverage")
    fresh = read("fresh.txt")
    require("replaying TensorFrontiers with --fresh" in fresh, "empty-environment replay")
    for record in [fresh, replay]:
        require("Exit status 0" in record, "replay exit status")
    print(f"Record matches {len(manifest)} files and {len(graph)} modules.")
    print(f"Checked {len(endpoints)} endpoints and {len(paths)} required proof dependencies.")
    print("For proof checking, run verify.py --fresh from TensorFrontiers/Lean.")


if __name__ == "__main__":
    validate()
