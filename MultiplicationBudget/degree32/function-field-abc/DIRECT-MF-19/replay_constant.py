"""Run the exact checks behind K-DEGREE.md and its endpoint supplements.

Run inside the MF-25 git checkout, with a history that contains PIN.
Only the seven required historical Python modules are materialized.
No git worktree, branch, remote, or tracked dependency is changed.
"""

import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import flint
import sympy

HERE = Path(__file__).resolve().parent
PIN = "ebd7f53001554bc0566b20fc881f3adabeaf2797"
UPSTREAM = [
    "a_exchange/boundary_chart/model.py",
    "a_exchange/boundary_chart/polynomial.py",
    "synthesis/a_shift_high.py",
    "synthesis/a_joint_certificate.py",
    "synthesis/a_uniform_axis.py",
    "synthesis/a_quadratic_line.py",
    "synthesis/a_quadratic_quartic.py",
]
CHECKS = [
    "division",
    "constant_fibre",
    "constant_axis",
    "resonant_fibre",
    "constant_poles",
    "constant_escape",
    "constant_orientation",
    "large_thin",
    "large_core",
    "large_annulus",
    "core_branches",
    "small_constant",
    "small_flags",
    "pole_sum",
]


def replay():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Use Python with assertions enabled.")
    print(
        "Python",
        sys.version.split()[0],
        "python-flint",
        flint.__version__,
        "SymPy",
        sympy.__version__,
        flush=True,
    )
    print("Pinned helper modules", PIN, flush=True)
    with TemporaryDirectory(prefix="mf25-replay-") as work:
        base = Path(work)
        for path in UPSTREAM:
            dest = base / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            data = subprocess.check_output(
                [
                    "git",
                    "cat-file",
                    "blob",
                    f"{PIN}:MultiplicationBudget/degree32/{path}",
                ],
                cwd=HERE,
            )
            dest.write_bytes(data)
        for check in CHECKS:
            print(f"\n== {check}.py ==", flush=True)
            argv = [sys.executable, "-B", "-X", "utf8", f"{check}.py"]
            if check in ("constant_escape", "large_thin"):
                argv.append(str(base / "synthesis"))
            subprocess.run(argv, check=True, cwd=HERE)
    print(f"\nAll {len(CHECKS)} local arithmetic checks completed.")
    print(
        "The global arguments and prior results cited in the text are not machine-checked by this driver."
    )


if __name__ == "__main__":
    replay()
