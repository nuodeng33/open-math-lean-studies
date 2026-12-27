#!/usr/bin/env python3
"""Rebuild in an empty directory, check the axiom inventory, and replay in Lean."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BOOK = HERE.parents[1] / "StructureCompetition" / "Lean"
ROOT = "RA18"
ROOTS = {ROOT: HERE, "StructureCompetition": BOOK, "FixedPointTheorems": HERE}
FLAGS = [
    "--trust=0",
    "-j1",
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
]
IMPORT = re.compile(r"^(?:public )?import (?:all )?([a-zA-Z0-9_.]+)\s*$", re.M)
BYPASS = re.compile(
    r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|"
    r"ofReduceBool|ofReduceNat|sorryAx)\b"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*args, cwd=HERE, env=None, echo=False):
    result = subprocess.run(
        list(map(str, args)),
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
    )
    if echo or result.returncode:
        print(result.stdout, end="", flush=True)
    require(result.returncode == 0, f"failed ({result.returncode}): {args}")
    return result.stdout


def source(name):
    return ROOTS[name.split(".")[0]] / Path(*name.split(".")).with_suffix(".lean")


def graph():
    order = {}
    active = set()

    def visit(name):
        if name in order:
            return
        require(name not in active, f"cyclic import at {name}")
        active.add(name)
        text = source(name).read_text(encoding="utf-8")
        require(not BYPASS.search(text), f"forbidden proof shortcut in {name}")
        direct = [s for s in IMPORT.findall(text) if s.partition(".")[0] in ROOTS]
        for dep in direct:
            visit(dep)
        active.remove(name)
        order[name] = direct

    visit(ROOT)
    files = {source(ROOT)}
    files.update((HERE / ROOT).rglob("*.lean"))
    files.update((HERE / "FixedPointTheorems").rglob("*.lean"))
    missing = files - {source(name) for name in order}
    require(not missing, f"modules absent from the root: {missing}")
    return order


def toolchain():
    version = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    sysroot = Path(run("lean", "--print-prefix").strip())
    exe = ".exe" if os.name == "nt" else ""
    lean = sysroot / "bin" / ("lean" + exe)
    checker = sysroot / "bin" / ("leanchecker" + exe)
    found = run(lean, "--version", echo=True)
    require(f"version {version}," in found, f"expected Lean {version}")
    require(checker.is_file(), f"missing {checker}")
    return lean, checker, sysroot


def dependencies(base):
    manifest = json.loads((HERE / "lake-manifest.json").read_text())
    packages = []
    for pkg in manifest["packages"]:
        if pkg["type"] == "path":
            require(
                pkg["name"] == "structure_competition" and (HERE / pkg["dir"]).resolve() == BOOK,
                "unexpected path dependency",
            )
            continue
        require(pkg["type"] == "git", "unexpected dependency type")
        path = base / pkg["name"]
        require(path.is_dir(), f"missing {path}, fetch the pinned dependencies first")
        rev = run("git", "rev-parse", "HEAD", cwd=path).strip()
        require(rev == pkg["rev"], f"revision mismatch for {path}")
        diff = run("git", "status", "--porcelain", "--untracked-files=no", cwd=path)
        require(not diff.strip(), f"modified tracked files in {path}")
        print(pkg["name"], rev, flush=True)
        lib = path / ".lake" / "build" / "lib" / "lean"
        for name in ROOTS:
            require(not (lib / name).exists(), f"unexpected project module in {path}")
            require(not (lib / f"{name}.olean").exists(), f"unexpected project root in {path}")
        packages.append(lib)
    return packages


def audit(env, lean, modules):
    result = run(lean, *FLAGS, "Audit.lean", env=env, echo=True)
    visited = set(re.findall(r"^MODULE (\S+)$", result, re.M))
    require(visited == set(modules), f"module mismatch in audit: {visited ^ set(modules)}")
    require(re.search(r"^PASS \d+ modules,", result, re.M), "missing audit verdict")
    pattern = r"^'([^']+)' depends on axioms: \[([^\]]*)\]$"
    endpoint = dict(re.findall(pattern, result, re.M))
    expected = set(
        re.findall(r"^#print axioms (\S+)$", (HERE / "Audit.lean").read_text(encoding="utf-8"), re.M)
    )
    require(expected and set(endpoint) == expected, "entry point list mismatch")
    for name, axioms in endpoint.items():
        require(
            set(re.split(r",\s*", axioms.strip())) <= {"propext", "Quot.sound", "Classical.choice"},
            f"unapproved dependency of {name}",
        )


def replay(env, checker, modules):
    result = run(checker, "-v", *ROOTS, env=env, echo=True)
    checked = re.findall(r"^replaying (\S+)$", result, re.M)
    require(len(checked) == len(modules), "unexpected replay count")
    require(set(checked) == set(modules), f"replay mismatch: {set(checked) ^ set(modules)}")


def verify(work, packages, fresh):
    modules = graph()
    controls = ["verify.py", "Audit.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    def snapshot():
        paths = [source(n) for n in modules] + [HERE / name for name in controls]
        return {
            file: hashlib.sha256(file.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            for file in paths
        }
    start = snapshot()
    for name in controls:
        print("CONTROL", name, start[HERE / name], flush=True)
    lean, checker, sysroot = toolchain()
    deps = dependencies(packages)
    lib = work / "lib"
    lib.mkdir()
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(map(str, [lib, *deps, sysroot / "lib" / "lean"])),
        LEAN_NUM_THREADS="1",
    )
    for i, name in enumerate(modules, 1):
        data = source(name).read_bytes().replace(b"\r\n", b"\n")
        print(f"[{i}/{len(modules)}] {name} {hashlib.sha256(data).hexdigest()}", flush=True)
        path = source(name)
        wd = ROOTS[name.partition(".")[0]]
        target = lib / Path(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        run(lean, *FLAGS, "-o", target, path.relative_to(wd), cwd=wd, env=env, echo=True)
    print("Compiled using", " ".join(FLAGS), flush=True)
    audit(env, lean, modules)
    replay(env, checker, modules)
    if fresh:
        log = run(checker, "-v", "--fresh", ROOT, env=env, echo=True)
        require(f"replaying {ROOT} with --fresh" in log, "fresh replay marker absent")
    require(snapshot() == start, "changed sources or controls during verification")
    print(f"Verified {len(modules)} modules and their proof dependencies.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=HERE / ".lake" / "packages")
    parser.add_argument("--out", type=Path, help="Keep the build in a new directory.")
    parser.add_argument(
        "--fresh", action="store_true", help="Also replay all imports from an empty kernel environment."
    )
    args = parser.parse_args()
    packages = args.packages.resolve()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        verify(args.out.resolve(), packages, args.fresh)
    else:
        with tempfile.TemporaryDirectory(prefix="ra18-check-") as tmp:
            verify(Path(tmp), packages, args.fresh)
