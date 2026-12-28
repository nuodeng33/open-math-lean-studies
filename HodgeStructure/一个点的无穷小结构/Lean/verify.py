"""Recompile the five proof modules and audit in a private build directory.

Usage (Lean 4.37.1 and Python 3.10+):
    python -B verify.py --packages PATH_TO_PREBUILT_DOT_LAKE_PACKAGES
or, from this directory after 'lake update' and 'lake exe cache get':
    python -B verify.py

No dependency downloads, project edits, or binary proof files are needed
from the study bundle. Only the preinstalled dependencies are loaded.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
MODULES = ("MixedTest", "OneLoss", "Visibility", "RadialFour", "SmoothFactor", "Audit")
TARGETS = "MixedTest.mixed_lower MixedTest.nonzero_product_lower MixedTest.mixed_upper MixedTest.exact_cost MixedTest.book_seven MixedTest.local_exact MixedTest.cut_blind MixedTest.cut_blind_many MixedTest.separation_exact MixedTest.output_injective MixedTest.same_loss MixedTest.output_zero_iff MixedTest.output_cost_exact MixedTest.cut_output_blind MixedTest.one_test_kernel MixedTest.length_kernel Radial.dimension_four Radial.definite_vanishes Radial.channels_injective Radial.only_origin Radial.radial_loss Radial.weighted_blind Radial.definite_vs_comparator Radial.split_detected Radial.radial_separation MixedTest.independent_prefixes MixedTest.smooth_lower MixedTest.smooth_exact MixedTest.arbitrary_factors_exact".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--packages", type=Path, default=ROOT/".lake"/"packages")
    cli.add_argument("--fresh", action="store_true",
                     help="in addition, replay all imports of Audit in a fresh kernel environment")
    cli.add_argument("--skip-replay", action="store_true",
                     help="skip leanchecker only, for systems without this executable")
    args = cli.parse_args()
    require(not (args.skip_replay and args.fresh), "Conflicting options")
    pkg = args.packages.resolve(strict=True)
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    require("version 4.37.1," in version, version)
    print(version, flush=True)
    rev = subprocess.check_output(["git", "-C", str(pkg/"mathlib"), "rev-parse", "HEAD"],
                                  text=True).strip()
    require(rev == REV, "Wrong mathlib revision: " + rev)
    print("mathlib", rev, flush=True)
    libs = [p/".lake"/"build"/"lib"/"lean" for p in sorted(pkg.iterdir())
            if (p/".lake"/"build"/"lib"/"lean").is_dir()]
    require((pkg/"mathlib"/".lake"/"build"/"lib"/"lean") in libs, "No mathlib oleans")
    with tempfile.TemporaryDirectory(prefix="onepoint_") as temp:
        dest = Path(temp)
        env = os.environ.copy()
        env.update(LEAN_PATH=os.pathsep.join(map(str, [dest]+libs)), LEAN_NUM_THREADS="1")
        # Use the same compiler inside and outside the ephemeral directory.
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT,
                                            text=True).strip())
        def run(command):
            exe = shutil.which(command[0], path=str(prefix/"bin"))
            require(exe, "Missing " + command[0])
            print("$", " ".join(command), flush=True)
            p = subprocess.run([exe, *command[1:]], cwd=dest, env=env, text=True,
                               encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(p.stdout, end="", flush=True)
            require(p.returncode == 0, "Nonzero exit code " + str(p.returncode))
            return p.stdout

        for name in MODULES:
            src = ROOT/(name+".lean")
            code = src.read_bytes()
            require(not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|sorryAx)\b",
                                  code), "Forbidden source token in " + name)
            print(name, hashlib.sha256(code).hexdigest(), flush=True)
            (dest/src.name).write_bytes(code)
            text = run(["lean", "-j1", "--trust=0", "-DwarningAsError=true",
                        "-o", name+".olean", name+".lean"])
            if name == "Audit":
                seen = {}
                for thm, body in re.findall(r"'((?:MixedTest|Radial)\.\w+)' depends on axioms:\s*\[([^\]]*)\]", text):
                    axioms = {x.strip() for x in body.split(",")}
                    require(axioms <= AXIOMS, "Unexpected axiom for " + thm)
                    seen[thm] = axioms
                require(set(seen) == set(TARGETS), "Audit mismatch")
                print("Axiom audit PASS:", len(seen), "declarations", flush=True)
        if not args.skip_replay:
            for name in MODULES[:-1]:
                run(["leanchecker", "--verbose", name])
            if args.fresh:
                run(["leanchecker", "--verbose", "--fresh", "Audit"])
            print("Kernel replay PASS", flush=True)
    print("Clean build PASS")


if __name__ == "__main__":
    main()
