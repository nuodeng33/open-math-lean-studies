"""Rebuild, audit all project declarations, and replay the compiled modules."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECT = "RankCompetition"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def run(*args, env=None):
    print("+", *args, flush=True)
    proc = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")
    if proc.returncode:
        print(proc.stdout)
        proc.check_returncode()
    return proc.stdout.strip()


def check_inputs():
    require((HERE / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean pin mismatch")
    packages = {e["name"]: e for e in json.loads((HERE / "lake-manifest.json").read_text())["packages"]}
    require(packages["mathlib"]["rev"] == MATHLIB, "Mathlib pin mismatch")
    require((HERE / packages["structure_competition"]["dir"]).resolve() ==
            (HERE / "../../StructureCompetition/Lean").resolve(), "StructureCompetition pin mismatch")
    paths = [HERE / "RankCompetition.lean", *sorted((HERE / PROJECT).rglob("*.lean"))]
    for path in paths:
        data = path.read_text(encoding="utf-8")
        banned = re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b", data)
        require(not banned, f"Review forbidden token {banned} in {path.name}")
    return {".".join(p.relative_to(HERE).with_suffix("").parts) for p in paths}


def replay(prefix, expected, env):
    report = run("leanchecker", "-v", prefix, env=env)
    seen = set(re.findall(r"^replaying (\S+)$", report, re.M))
    require(expected <= seen, f"Missing {prefix} replay: {sorted(expected-seen)}")
    print(f"{len(seen)} modules replayed for {prefix}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Local pinned lean-statements/ for offline preparation")
    parser.add_argument("--no-replay", action="store_true", help="Run the Lean audit without leanchecker")
    opts = parser.parse_args()
    if opts.source:
        opts.source = opts.source.resolve()
    os.chdir(HERE)
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    modules = check_inputs()
    version = run("lean", "--version")
    require("version 4.37.1," in version, version)
    print(version)
    extra = ("--source", str(opts.source)) if opts.source else ()
    print(run(sys.executable, "prepare.py", *extra))
    nla = {".".join(Path(s).with_suffix("").parts) for s in json.loads(
        (HERE / "tr06.lock.json").read_text(encoding="utf-8"))}
    require(len(nla) == 140, "Wrong TR-06 source count")
    text = run("lake", "build", "NLA", PROJECT)
    print(text.splitlines()[-1])
    lean_path = run("lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])")
    env = dict(os.environ, LEAN_PATH=lean_path)
    report = run("lean", "--trust=0", "-DwarningAsError=true", "Audit.lean", env=env)
    print(report)
    # Lean wraps lists of axioms at the pretty printer's column limit.
    printed = re.findall(r"^'(\S+)' depends on axioms:\s*\[([^]]*)\]", report, re.M)
    asked = re.findall(r"^#print axioms (\S+)", (HERE / "Audit.lean").read_text(encoding="utf-8"), re.M)
    require(asked and [n for n, _ in printed] == asked, "Incomplete public axiom audit")
    for name, axioms in printed:
        require({part.strip() for part in axioms.split(",")} <= ALLOWED, "Unapproved axiom in " + name)
    checked = set(re.findall(r"^MODULE (\S+)$", report, re.M))
    require(checked == modules, "Mismatched project module coverage " + str(checked ^ modules))
    require(re.search(r"^PASS \d+ modules, \d+ declarations, \d+ theorem constants$", report, re.M),
            "Missing proof-body audit")
    if not opts.no_replay:
        replay(PROJECT, modules, env)
        replay("NLA", nla, env)
        replay("StructureCompetition",
               {"StructureCompetition.FiniteCover", "StructureCompetition.SemiGeometry.Maximal",
                "StructureCompetition.RealProjection.Quantifiers"}, env)
    print("PASS RankCompetition" + (" without external replay" if opts.no_replay else ""))


if __name__ == "__main__":
    main()
