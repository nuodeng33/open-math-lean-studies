"""Discover rational certificate data. NumPy is used only for finding candidates."""

import json
from fractions import Fraction as Q
from pathlib import Path
from math import prod

import numpy as np

from verify import C, INDICES, MASKS, bounds, parse_patch, verify


EXACT = np.array(C, dtype=float)
BITS = 32
DEN = 1 << BITS


def rounded(n):
    return int(round(float(n) * DEN))


def solution_data(q):
    q = float(q)
    coeff = EXACT @ np.array([q ** j for j in range(11)])
    dq = EXACT @ np.array([0.0] + [j * q ** (j - 1) for j in range(1, 11)])

    def evaluate(z):
        products = np.array([prod(z[i] for i in INDICES if m & (1 << i)) for m in MASKS])
        jac = np.column_stack([sum((coeff[:, m] * products[m ^ (1 << i)]
                                    for m in MASKS if m & (1 << i))) for i in INDICES])
        return coeff @ products, jac, dq @ products

    z = np.array([0.36, 0.41, 0.48, 0.58])
    for _ in range(20):
        f, jac, df = evaluate(z)
        if np.linalg.norm(f, np.inf) < 2e-14:
            ji = np.linalg.inv(jac)
            return z, -ji @ df, ji
        z -= np.linalg.solve(jac, f)
    raise ArithmeticError("Could not locate the expected branch")


def make_patch(lo, hi):
    mid, half = (lo + hi) / 2, (hi - lo) / 2
    z, slope, inv = solution_data(mid)
    patch = {"lo": str(lo), "hi": str(hi), "bits": BITS,
             "b": [rounded(x) for x in z], "s": [rounded(float(half) * x) for x in slope],
             "R": [[rounded(x) for x in row] for row in inv]}
    # The exact quadratic Taylor defect scales as half**2. No floating
    # decisions are used by the verifier; this only chooses a candidate box.
    patch["r"] = rounded(max(2e-7, 5 * float(half) ** 2))
    return patch


def cover(lo, hi, depth=0):
    patch = make_patch(lo, hi)
    bds = bounds(parse_patch(patch))
    bound = max(max(pair) for pair in bds)
    if bound < 1:
        print(f"accepted [{lo},{hi}], bound {float(bound):.4f}", flush=True)
        return [patch]
    if depth > 14:
        raise ArithmeticError(f"Cannot certify [{lo},{hi}]")
    mid = (lo + hi) / 2
    return cover(lo, mid, depth + 1) + cover(mid, hi, depth + 1)


if __name__ == "__main__":
    record = {"dimension": 4, "patches": cover(Q(1, 3), Q(1, 2))}
    verify(record)
    path = Path(__file__).with_name("certificate.json")
    path.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {path.name} ({len(record['patches'])} certified patches).")
