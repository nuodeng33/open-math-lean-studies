"""Replay the full product20 coefficient cube at X^32 + X^31."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from degree32.product20_cube import DEN, verify_cube


def verify(data):
    target = [0] * 33
    target[32] = DEN
    target[31] = DEN
    verify_cube(data, target=target, fixed_columns=(1, 20),
                source_radius=DEN >> 23, target_radius=DEN >> 38)
    print("Verified all 33 monomial coefficients within 2^-38 of X^32 + X^31.")


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("certificate.json").read_text()))
