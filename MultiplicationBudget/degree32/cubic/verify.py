"""Replay the full product20 coefficient cube at the sparse cubic target."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from degree32.product20_cube import DEN, verify_cube


def verify(data):
    target = [0] * 33
    target[32] = DEN
    target[3] = -788978928213 * (DEN >> 46)
    verify_cube(data, target=target, fixed_columns=(1, 13),
                source_radius=3 * (DEN >> 19), target_radius=DEN >> 26)
    print("Verified all 33 monomial coefficients within 2^-26 of the sparse target.")


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("certificate.json").read_text()))
