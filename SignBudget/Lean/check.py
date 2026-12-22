"""Rebuild the MF-01 library, check the public statements and replay project modules.
Run from the directory containing lean-toolchain with python3 check.py.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, env=None):
    result = subprocess.run(
        args,
        check=False,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
    )
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(f"{args} failed ({result.returncode})")
    return result.stdout.strip()


def check_sources():
    files = [
        Path("SignBudget.lean"),
        *sorted(Path("SignBudget").rglob("*.lean"), key=Path.as_posix),
    ]
    modules = {".".join(f.with_suffix("").parts): f for f in files}
    require(len(modules) > 1, "No library modules")
    reached = set()
    todo = ["SignBudget"]
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        require(name in modules, f"Unknown project module {name}")
        reached.add(name)
        src = modules[name].read_text(encoding="utf-8")
        require(src.startswith("module\n"), f"Module system expected in {name}")
        todo.extend(
            re.findall(r"(?m)^(?:public )?import (SignBudget(?:\.\w+)*)\s*$", src)
        )
    require(reached == set(modules), f"Unimported files {set(modules) - reached}")
    h = hashlib.sha256()
    for f in files + [
        Path("Audit.lean"),
        Path("lean-toolchain"),
        Path("lakefile.toml"),
        Path("lake-manifest.json"),
    ]:
        src = f.read_text(encoding="utf-8")
        if f.suffix == ".lean":
            for token in [
                "sorry",
                "admit",
                "axiom",
                "native_decide",
                "implemented_by",
                "unsafe",
                "extern",
                "ofReduceBool",
            ]:
                require(
                    not re.search(r"\b" + token + r"\b", src),
                    f"Unexpected {token} in {f}",
                )
        h.update(f.as_posix().encode() + b"\0" + src.encode() + b"\0")
    print("Library, audit and Lake inputs (UTF-8, LF), SHA-256", h.hexdigest())
    print(
        f"Import closure and source scan passed for {len(files) - 1} library files and the entry point"
    )
    return sorted(reached)


def check_axioms():
    expected = re.findall(
        r"(?m)^#print axioms (\S+)$", Path("Audit.lean").read_text(encoding="utf-8")
    )
    require(
        expected and len(expected) == len(set(expected)),
        "Missing or duplicate axiom queries",
    )
    for item in [
        "MF01.oneRoot_bounds",
        "MF01.oneRoot_asymptotic",
        "MF01.oneRoot_rational_witness",
        "MF01.witnessTest_sound",
        "Rate.one_per_bit",
        "Four.matching",
        "MF01.positive_bound",
        "MF01.positive_tendsto",
        "MF01.endpoint",
        "MF01.sharp_four",
        "MF01.leading_constant_range",
    ]:
        require("SignBudget." + item in expected, f"Missing main theorem {item}")
    report = run(
        "lake",
        "env",
        "lean",
        "--trust=0",
        "-DwarningAsError=true",
        "-j",
        "2",
        "Audit.lean",
    )
    print(report)
    found = []
    for line in report.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match, f"Unexpected audit output {line!r}")
        found.append(match.group(1))
        require(
            set(match.group(2).split(", "))
            <= {"propext", "Classical.choice", "Quot.sound"},
            f"Unexpected axiom in {line!r}",
        )
    require(expected == found, "Axiom report does not match Audit.lean")
    print(f"Axiom checks passed for {len(found)} statements")


def main():
    os.chdir(Path(__file__).resolve().parent)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    modules = check_sources()
    version = run("lean", "--version")
    require(
        "version " + Path("lean-toolchain").read_text().strip().split(":v")[-1] + ","
        in version,
        "Wrong Lean",
    )
    print(version)
    print(run("lake", "--version"))
    build = run("lake", "build", "SignBudget")
    require("warning:" not in build, build)
    print(build.splitlines()[-1])
    packages = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))[
        "packages"
    ]
    for pkg in packages:
        rev = run("git", "-C", ".lake/packages/" + pkg["name"], "rev-parse", "HEAD")
        require(rev == pkg["rev"], f"Revision mismatch for {pkg['name']}")
        print(pkg["name"], rev)
    check_axioms()
    # Avoid loading every dependency into a new checker per declaration.
    # Each project module is replayed individually against its imported environment.
    env = dict(
        os.environ,
        LEAN_PATH=run("lake", "env", "printenv", "LEAN_PATH"),
        LEAN_NUM_THREADS="1",
    )
    result = run("leanchecker", "-v", "SignBudget", env=env)
    replayed = sorted(re.findall(r"(?m)^replaying (\S+)$", result))
    require(replayed == modules, f"Wrong module list in replay\n{result}")
    for mod in replayed:
        print("Replayed", mod, flush=True)
    print(f"PASS ({len(modules) - 1} modules plus entry point)")


if __name__ == "__main__":
    main()
