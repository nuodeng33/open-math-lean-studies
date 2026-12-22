"""One universal Taylor center for real ascent through a linear family."""

import json
import math
from fractions import Fraction
from pathlib import Path

from flint import arb, arb_mat, ctx

from seven_cubic_reverse import evaluate

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 300
scale, seed = json.loads(Path(__file__).with_name("taylor44_seed.json").read_text())
assert scale == 32 and len(seed) == 43
target = []
for j in range(45):
    value = sum(
        Fraction(
            math.factorial(44) * math.comb(k, j) * (-1) ** (k - j),
            math.factorial(k) * scale ** (44 - j),
        )
        for k in range(j, 45)
    )
    target.append(value)
assert target[-2:] == [0, 1]
for j in range(45):
    recovered = sum(
        target[k] * Fraction(scale ** (44 - k) * math.comb(k, j), math.factorial(44))
        for k in range(j, 45)
    )
    assert recovered == Fraction(1, math.factorial(j))
q = arb_mat(
    [
        [arb(t.numerator) / t.denominator - int(j == 3)]
        for j, t in enumerate(target[:43])
    ]
)


def value(z):
    F, M = evaluate(z)
    return F - q, M


z = [arb(t) / 10**16 for t in seed]
for _ in range(4):
    f, m = value(z)
    step = m.inv() * f
    z = [(a - step[i, 0]).mid() for i, a in enumerate(z)]
f, m = value(z)
P = m.inv()
I = arb_mat([[int(i == j) for j in range(43)] for i in range(43)])
r = arb(2) ** -50
box = [x + arb(0, r) for x in z]
assert box[23] > arb(1) / 4
assert not (box[15] ** 2 - box[23] * box[19] ** 2).contains(0)
_, J = value(box)


def norm(M):
    return max(
        sum(abs(M[i, j]) for j in range(M.ncols())).upper() for i in range(M.nrows())
    )


assert norm(P) < 2**18
assert norm(P * f) < arb(2) ** -130
assert norm(I - P * J) < arb(1) / 4
assert arb(2) ** -130 + 2**18 * arb(2) ** -72 + r / 4 < r
print("PASS: q(X)=44! E44(32X-1)/32^44. All shifted coefficients checked.")
print("43 independent parameters. Squared spacing > 1/4.")
print("Box radius 2^-50. Inverse bound 2^18, residual step < 2^-130, defect < 1/4.")
print("Regular real inversion for maximum coefficient distance <= 2^-72.")
