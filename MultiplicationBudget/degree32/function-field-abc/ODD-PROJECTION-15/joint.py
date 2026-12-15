"""Two Frobenius classes and the exact joint interpolation ranks.

Run python -B joint.py from the directory with python-flint installed.
Only the existing circuit check and two sets of proposed (r,x) data
are used. Neither the factorization patterns nor any linear relations
among the three remaining outputs are input.
"""

import json
import math
from pathlib import Path

from flint import nmod_mat
from three_cert import ONE, Circuit, Poly, Y, p
from three_data import WITNESS

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 1155


def solve(data, t, degrees):
    v, w = data
    mod = Poly(list(v), p)
    assert mod.degree() == N and mod.gcd(mod.derivative()) == ONE
    without = Y[14]
    try:
        Y[14] = t
        residuals = Circuit(mod, Poly(list(w), p)).verify(14)[:3]
    finally:
        Y[14] = without
    parts = mod.factor()[1]
    assert all(e == 1 for _, e in parts)
    assert sorted(f.degree() for f, _ in parts) == degrees
    print("Y14", t, "cycles", degrees)
    return mod, residuals


def monomials(top):
    for h in range(top + 1):
        for a in range(h + 1):
            for b in range(h - a + 1):
                yield a, b, h - a - b


def interpolation(mod, values):
    keys = list(monomials(19))
    ix = {m: i for i, m in enumerate(keys)}
    cut = [math.comb(3 + j, 3) for j in range(20)]
    polys = [ONE]
    for a, b, c in keys[1 : cut[18]]:
        if a:
            z = values[0] * polys[ix[(a - 1, b, c)]]
        elif b:
            z = values[1] * polys[ix[(a, b - 1, c)]]
        else:
            z = values[2] * polys[ix[(a, b, c - 1)]]
        polys.append(z % mod)
    assert len(polys) == 1330
    coeff = [[int(z[i]) for z in polys] for i in range(N)]
    A = nmod_mat([row[: cut[17]] for row in coeff], p)
    assert A.rank() == cut[17] == 1140
    B = nmod_mat(coeff, p)
    assert B.rank() == N
    K, h = B.nullspace()
    assert h == 175
    # Individual nonconstant residuals separate via the group argument.
    # Here verify the stronger degree-18 generation.
    C = nmod_mat(4 * h, cut[19], p)
    for j, direction in enumerate(keys[:4]):
        for k, m in enumerate(keys[: cut[18]]):
            target = ix[tuple(a + b for a, b in zip(m, direction, strict=True))]
            for s in range(h):
                C[j * h + s, target] = K[k, s]
    assert C.rank() == cut[19] - N == 385
    print("Rank in degrees 17,18:", cut[17], N)
    print("Number of generators and rank through degree 19:", h, C.rank())


if __name__ == "__main__":
    assert all(p % d for d in range(2, math.isqrt(p) + 1))
    first = [1, 1, 2, 24, 43, 77, 142, 206, 659]
    second = [2, 2, 2, 3, 37, 109, 134, 866]
    mod, values = solve(WITNESS[14], 197, first)
    solve(
        json.loads(Path(__file__).with_name("frobenius.json").read_text("ascii")),
        201,
        second,
    )
    assert first[-1] > N // 2 and all(659 % d for d in range(2, math.isqrt(659) + 1))
    assert math.lcm(*(k for k in first if k != 659)) % 659
    assert second.count(3) == 1 and math.lcm(*(k for k in second if k != 3)) % 3
    assert (N - len(first)) % 2 == 0 and (N - len(second)) % 2 == 1
    interpolation(mod, values)
