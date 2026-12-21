"""Quadratic difference used in section 11 of DOUBLE-CROSSING.md."""

import paired_rho as rho
from paired_jet import A, Q, jet, show, skeleton, x

b, c, st = skeleton()
diffs = []
for delta in [0, 1, 2]:
    c0 = c + delta * Q
    base = x**56 + 4 * A * x**42 + 4 * b * x**35 + 4 * c0 * x**28
    a = [jet(b, c0, z)[0] for z in st]
    ap = [rho.audit(z, base)[0] for z in st]
    print([show(q) for q in a])
    assert all((q - p).contains(0) for q, p in zip(a, ap))
    diffs.append(a[0] - a[1])
print("Second diff", (diffs[2] - 2 * diffs[1] + diffs[0]).str(18))

assert -140 < 1000 * (diffs[2] - 2 * diffs[1] + diffs[0]) < -139
print("PASS")
