"""Build, audit proof dependencies and replay the project. Python 3.11+."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
SIGN = HERE.parent.parent / "SignBudget" / "Lean"
SC_REV = "33b417a6821d34a284b3c8b116e5612eaff7d356"
MF_SHA = "d224e65331ae8a863bf6696654a7e46b54b089091c2b44fa8f87c173590195e0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)\s*$", re.M)
BANNED = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|"
    r"ofReduceBool|ofReduceNat|run_cmd|run_tac|elab_rules)\b"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, env=None):
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8")
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(f"{cmd} failed ({p.returncode})")
    return p.stdout.strip()


def read(path):
    return path.read_text(encoding="utf-8")


def library(root, name):
    return [root / f"{name}.lean", *sorted((root / name).rglob("*.lean"), key=Path.as_posix)]


def module_names(root, files):
    return {".".join(p.relative_to(root).with_suffix("").parts) for p in files}


def fingerprint(root, files):
    h = hashlib.sha256()
    for f in files:
        h.update(f.relative_to(root).as_posix().encode() + b"\0" + read(f).encode() + b"\0")
    return h.hexdigest()


def scan_inputs():
    base = ["Audit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    prior = library(SIGN, "SignBudget")
    require(len(prior) == 102, "MF-01 module count changed")
    require(fingerprint(SIGN, prior + [SIGN / f for f in base]) == MF_SHA,
            "MF-01 sources differ from 672fbd9b")
    print("MF-01 snapshot", MF_SHA)
    project = library(HERE, "SignCompetition")
    for file in project:
        src = read(file)
        require(src.startswith("module\n"), f"Expected module header in {file.name}")
        require(not BANNED.search(src), f"Review disallowed token in {file.name}")
    print("Bridge snapshot", fingerprint(HERE, project + [HERE / f for f in base]))
    config = tomllib.loads(read(HERE / "lakefile.toml"))
    require(config.get("moreLeanArgs") == ["--trust=0", "-DwarningAsError=true"],
            "Strict library flags changed")
    require(read(HERE / "lean-toolchain").strip() == "leanprover/lean4:v4.37.1",
            "Toolchain pin changed")
    return module_names(HERE, project), module_names(SIGN, prior)


def verify_pins():
    manifest = json.loads(read(HERE / "lake-manifest.json"))
    packages = {p["name"]: p for p in manifest["packages"]}
    require((HERE / packages["sign_budget"]["dir"]).resolve() == SIGN.resolve(),
            "Unexpected MF-01 dependency")
    sc = packages["structure_competition"]
    require(sc["rev"] == SC_REV and sc["subDir"] == "StructureCompetition/Lean",
            "Unexpected StructureCompetition pin")
    for p in packages.values():
        if p["type"] == "git":
            path = HERE / manifest["packagesDir"] / p["name"]
            require(run("git", "-C", path, "rev-parse", "HEAD") == p["rev"],
                    f"Unexpected checkout for {p['name']}")
    checkout = HERE / manifest["packagesDir"] / sc["name"]
    run("git", "-C", checkout, "diff", "--exit-code", "HEAD", "--", sc["subDir"])
    print("Pinned git packages checked. StructureCompetition", SC_REV)
    return checkout / sc["subDir"]


def reachable(roots):
    seen = {key: set() for key in roots}
    stack = ["SignCompetition"]
    while stack:
        name = stack.pop()
        ns = name.split(".")[0]
        if ns not in roots or name in seen[ns]:
            continue
        source = roots[ns].joinpath(*name.split(".")).with_suffix(".lean")
        require(source.is_file(), f"Missing module {name}")
        seen[ns].add(name)
        stack.extend(IMPORT.findall(read(source)))
    return seen


def audit(path, env, modules=None):
    output = run("lean", "--trust=0", "-DwarningAsError=true", "-j1", path, env=env)
    print(output)
    expected = re.findall(r"^#print axioms (\S+)$", read(path), re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    require(expected and len(set(expected)) == len(expected), "Bad axiom query list")
    require([n for n, _ in reports] == expected, "Missing axiom output")
    for name, axs in reports:
        require(set(axs.split(", ")) <= AXIOMS, f"Unexpected axioms for {name}")
    if modules is not None:
        loaded = re.findall(r"^MODULE (\S+)$", output, re.M)
        require(sorted(loaded) == sorted(modules), "Bridge import coverage mismatch")
        checks = re.findall(r"^PROOF (\S+) -> (\S+)$", output, re.M)
        require(len(checks) == len(set(checks)) and len(checks) >= 25, "Incomplete proof audit")
        require(re.search(r"^PASS \d+ modules, \d+ declarations, \d+ theorem constants$",
                          output, re.M), "Incomplete declaration scan")
        print("Checked proof dependencies", len(checks))
    print("Checked public axiom queries", len(reports), flush=True)


def replay(prefix, expected, env):
    print(f"Replaying {prefix} ({len(expected)} required modules)", flush=True)
    result = run("leanchecker", "-v", prefix, env=env)
    got = set(re.findall(r"^replaying (\S+)$", result, re.M))
    require(expected <= got, f"Missing modules in {prefix} replay: {expected - got}")
    if prefix != "StructureCompetition":
        require(got == expected, f"Unexpected modules: {got - expected}")
    print(f"Replayed {len(got)} {prefix} modules", flush=True)


def main():
    os.chdir(HERE)
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    project, sign = scan_inputs()
    version = run("lean", "--version")
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    build = run("lake", "build", "SignCompetition")
    require("warning:" not in build, build)
    print(build.splitlines()[-1])
    sc = verify_pins()
    sources = reachable({"SignCompetition": HERE, "SignBudget": SIGN, "StructureCompetition": sc})
    require(sources["SignCompetition"] == project, "Unimported bridge modules")
    require(sources["SignBudget"] == sign, "MF-01 not fully imported")
    require("StructureCompetition.StableCore.CoreEquivalence" in sources["StructureCompetition"]
            and "StructureCompetition.SemiGeometry.Minima" in sources["StructureCompetition"],
            "Missing P0/P1 imports")
    env = dict(os.environ, LEAN_PATH=run("lake", "env", "printenv", "LEAN_PATH"),
               LEAN_NUM_THREADS="1")
    audit(SIGN / "Audit.lean", env)
    audit(HERE / "Audit.lean", env, project)
    for prefix in ["SignCompetition", "StructureCompetition", "SignBudget"]:
        replay(prefix, sources[prefix], env)
    print("PASS sign_competition", flush=True)


if __name__ == "__main__":
    main()
