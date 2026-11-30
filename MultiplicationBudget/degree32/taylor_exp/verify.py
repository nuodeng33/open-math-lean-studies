"""Check the exact target, interval enclosure, and five-gate obstruction."""
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from degree32.product20_cube import DEN, verify_cube


def main():
    scale = 24
    target = [
        sum(Fraction(factorial(32) * comb(k, j) * (-1)**(k-j),
                     factorial(k) * scale**(32-j)) for k in range(j, 33))
        for j in range(33)
    ]
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    rounded = [round(DEN * value) for value in target]
    assert all(abs(DEN * value - u) <= 1 for value, u in zip(target, rounded))
    verify_cube(data, target=rounded, fixed_columns=(1, 24),
                source_radius=1 << 38, target_radius=1)

    for k in range(33):
        recovered = sum(target[j] * Fraction(scale**(32-j) * comb(j, k), factorial(32))
                        for j in range(k, 33))
        assert recovered == Fraction(1, factorial(k))

    root = [Fraction(1)]
    for j in range(1, 18):
        root.append((target[32-j] - sum(root[i]*root[j-i] for i in range(1, j))) / 2)
    assert root[17] == Fraction(-4514400312954241, 277326388342554624)
    print("Verified the real six-product enclosure and all 33 Taylor coefficients.")
    print("The five-product square-root obstruction is", root[17])


if __name__ == "__main__":
    main()
