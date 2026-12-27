#!/usr/bin/env python3
"""Check source hashes and the internal consistency of the recorded verifier output.
This is a lightweight integrity check. Run Lean/verify.py --fresh for a proof replay.
"""
import collections
import hashlib
import importlib.util
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "Lean"
TOP = ROOT.parent


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    spec = importlib.util.spec_from_file_location("verify", LEAN / "verify.py")
    verify = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verify)
    graph = verify.graph()
    hashes = {}
    for line in (HERE / "sources.sha256").read_text(encoding="utf8").splitlines():
        h, file = line.split("  ", 1)
        path = (ROOT / file).resolve()
        check(path.is_relative_to(TOP), "outside repository")
        check(digest(path) == h and path not in hashes, f"digest mismatch or duplicate at {file}")
        hashes[path] = h
    report = (HERE / "verify.log").read_text(encoding="utf8")
    check("Compiling " + " ".join(verify.FLAGS) in report, "compiler options")
    check("version 4.37.1," in report, "version")
    modules = re.findall(r"^\[(\d+)/(\d+)\] (\S+) ([0-9a-f]{64})$", report, re.M)
    check(len(modules) == len(graph), "module count")
    for j, (name, entry) in enumerate(zip(graph, modules), 1):
        number, count, mod, sha = entry
        check(int(number) == j and int(count) == len(graph) and name == mod, name)
        check(sha == hashes[verify.source(name).resolve()], name + " hash")
    check(set(re.findall(r"^MODULE (\S+)$", report, re.M)) == set(graph), "audit coverage")
    matches = re.findall(r"^PASS (\d+) modules, (\d+) declarations, (\d+) theorem constants$", report, re.M)
    check(len(matches) == 1 and int(matches[0][0]) == len(graph), "axiom inventory")
    audit = (LEAN / "Audit.lean").read_text(encoding="utf8")
    expected = set(re.findall(r"^#print axioms (\S+)$", audit, re.M))
    observed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.M)
    check(expected and expected == {x for x, _ in observed}, "entry points")
    for name, deps in observed:
        check({a.strip() for a in deps.split(",")} <= {"propext", "Quot.sound", "Classical.choice"},
              "axioms of " + name)
    proof = re.findall(r"^PROOF (\S+) -> (\S+)$", report, re.M)
    check(proof and all(x in expected for x, _ in proof), "dependency roots")
    check(len(proof) == len(re.findall(r"^    [\x60]{2}", audit, re.M)), "dependency count")
    check(collections.Counter(re.findall(r"^replaying (\S+)$", report, re.M)) ==
          collections.Counter(graph.keys()), "project replay")
    check("replaying FixedXC with --fresh" in report and
          "Replay complete. Local object hashes unchanged." in report and
          report.endswith(f"Verified {len(graph)} modules and their proof dependencies.\n"),
          "fresh replay")
    for module in ("Power", "GeometricFacets"):
        seen = set()
        pending = ["FixedXC." + module]
        while pending:
            x = pending.pop()
            if x in seen or not x.startswith("FixedXC."):
                continue
            seen.add(x)
            pending.extend(graph[x])
        manifest = "".join(f"{hashes[verify.source(x).resolve()]}  {verify.source(x).name}\n" for x in sorted(seen))
        check(hashlib.sha256(manifest.encode()).hexdigest() in
              (HERE / "power-audit.md").read_text(encoding="utf8"), module + " review digest")
    print(f"Consistent record for {len(graph)} modules, {len(expected)} endpoints, {len(proof)} proof paths.")
    print(f"Checked {len(hashes)} pinned source files.")


if __name__ == "__main__":
    main()
