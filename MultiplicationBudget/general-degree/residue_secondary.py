"""Highest orders of the full correction. xx, yy and zz are x/s^3, y/s^3, z0/s^5."""

from sympy import Rational, expand

from residue_five import (
    E2,
    E3,
    C,
    H,
    J,
    L,
    P,
    R,
    Sn,
    Z,
    beta,
    m,
    mark,
    mul,
    n,
    neg,
    p,
    plus,
    psi,
    q,
    scale,
    u,
    v,
    xx,
    yy,
    z1,
    z2,
    zz,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def shift(A, b, c, weight=0):
    return {j + b: scale(u0, c, weight) for j, u0 in A.items()}


def cut(A, k):
    return {j: x0 for j, x0 in A.items() if j <= k}


Del = plus(plus(neg, shift(Sn, 12, xx)), plus(shift(psi, 16, yy, 4), {20: {0: zz}}))
Upr = cut(P(J, Del), 24)
G = cut(plus(C, shift(Del, 0, -1)), 20)
F = plus(
    plus(mark, {i + 4: mul(c, beta) for i, c in G.items()}), plus(Upr, {24: {0: xx**2}})
)
Eyr = plus(Z, shift(P(F, G), 0, -1))
for block, ix in [(P(H, L), 32), (H, 36)]:
    n0 = Eyr[ix]
    Eyr = plus(Eyr, {ix + o: mul(scale(n0, -1), v0) for o, v0 in block.items()})

Jd = P(J, Del)


def value(poly, pos, order):
    return poly[pos].get(pos - 4 * order, R.zero)


def err(index, order):
    return value(Eyr, 44 - index, order)


def combined(a0, level):
    return (
        err(8 - a0, level)
        - err(12 - a0, level - 1)
        + xx * value(Jd, 24 + a0, level - 3)
    )


for index, highest in [(11, 6), (10, 7), (9, 7), (7, 7), (6, 8), (5, 8), (3, 8)]:
    cap = 44 - index
    assert all(not v0 or w0 >= cap - 4 * highest for w0, v0 in Eyr[cap].items())
for index, z in [(10, z1), (9, z2), (7, u * z2 + v * z1)]:
    assert err(index, 7) == -(3 * xx**2 + 2 * zz) * z
print("largest weights and the shared coefficient at 10,9,7 verified")

for a0, negative, r0 in [(2, E2, p), (3, E3, q)]:
    assert combined(a0, 8) == 0
    T = combined(a0, 7)
    assert T.diff(negative) == -(xx**2)
    assert T.diff(r0) == 3 * xx**2
    rest = T + xx**2 * (negative - 3 * r0)
    assert all(
        rest.diff(vv) == 0
        for vv in R.gens
        if str(vv) in {"f1", "f2", "f4", "t", "E0", "E2", "E3", "E4", "b", "p", "q"}
    )
    assert (
        expand(
            err(8 - a0, 8)
            .as_expr()
            .subs(
                {
                    "r": 0,
                    "zz": -xx.as_expr(),
                    "i": m.as_expr() / 2,
                    "l": n.as_expr() / 2,
                }
            )
            + xx.as_expr()
            * (3 * xx.as_expr() - 2)
            * (m if a0 == 2 else n).as_expr()
            / 2
        )
        == 0
    )
print("two cancellations, four derivatives and bounded remainders verified")
assert 4 * Rational(2, 3) ** 2 == Rational(16, 9)
