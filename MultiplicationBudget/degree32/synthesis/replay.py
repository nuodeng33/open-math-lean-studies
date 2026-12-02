"""Replay the four source reports and the synthesis arithmetic with standard Python."""

import hashlib
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "inputs/contact/verify_contact.py",
    "inputs/contact/weighted_fibres.py",
    "inputs/six/verify.py",
    "inputs/five-d/verify.py",
    "inputs/five-c/verify.py",
    "../cubic/verify.py",
    "contact_shapes.py",
    "cyclic_contact.py",
    "five_bridge.py",
    "four_real_branches.py",
    "schubert_direction.py",
    "schubert_vertical.py",
    "bc_common.py",
    "tail_signs.py",
    "cofactor_monodromy.py",
    "root_pencil_curve.py",
    "five_next.py",
    "vertical_next.py",
    "a_prefix_inverse.py",
    "a_quartic_wall.py",
    "c_wall_duals.py",
    "c_norm_filter.py",
    "repeated_root_pencil.py",
    "two_support.py",
    "sparse_directions.py",
    "vertical_third.py",
    "five_third.py",
    "five_residue_rur.py",
    "h_zero.py",
    "d1_chart.py",
    "d1_simple_fiber.py",
    "rur_support_data.py",
    "vertical_endpoint.py",
    "prefix_condition.py",
    "equivariant_b11.py",
    "weighted_b_direction.py",
)


def main():
    inputs = ROOT / "inputs"
    for row in (inputs / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        if hashlib.sha256((inputs / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Input hash mismatch for {name}")
    print("All source hashes match.", flush=True)
    for name in SCRIPTS:
        print(name, flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / name)], cwd=ROOT, check=True)
    print(f"Passed all {len(SCRIPTS)} exact checks.")


if __name__ == "__main__":
    main()
