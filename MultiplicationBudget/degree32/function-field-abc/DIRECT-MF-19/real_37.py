"""Symbolic identities for REAL-37.md, from the original two divisions."""

from division import (
    G,
    L,
    P,
    a,
    b,
    coeffs,
    f,
    g,
    k,
    one,
    ring,
    solve65,
    substitute,
    tilt,
    x,
    y,
    z,
)
from flint import fmpq


def leading(pol, variables, weight, power):
    terms = {}
    for m, c in pol.to_dict().items():
        degree = sum(m[i] * d for i, d in zip(variables, weight, strict=True))
        assert degree <= power
        if degree == power:
            terms[m] = c
    return ring.from_dict(terms)


def check(index):
    p = x - 4 * a
    beta = y - 4 * b
    T = f.derivative(2).derivative(2)
    if index == 2:
        ia, ib, A, B, s, t0, C, theta = (
            3,
            4,
            p,
            beta,
            one,
            y - 3 * b,
            y * (x - a) - z,
            a - x,
        )
    else:
        ia, ib, A, B, s, t0, C, theta = (
            4,
            3,
            beta,
            p,
            3 * b - y,
            -one,
            -beta,
            ring.constant(0),
        )
    U, V = ring.gen(ia), ring.gen(ib)
    sign = 1 if index == 2 else -1
    D = tilt(index)
    Gstar = sign * solve65(G)
    P0 = P.subs({5: 0})
    D0 = D.subs({5: 0})
    axes = (2, ia, ib, 5)
    assert k == -f.derivative(2) - B * U - A * V
    assert coeffs(P0, ia)[-1] + B * theta == C
    pp = U * P0 - k * D0
    assert pp.degrees()[ia] == pp.degrees()[ib] == 3
    assert coeffs(pp, ia)[3] == C
    assert coeffs(pp, ib)[3] == A * s
    assert leading(P, axes, (2, 1, 3, 4), 7) == A * V * (3 * L**2 - 2 * g)
    assert leading(Gstar, axes, (2, 1, 3, 4), 11) == V * (
        A * g * (3 * L**2 - g) + 4 * s * L * V**2
    )
    assert leading(D, axes, (2, 1, 3, 4), 6) == A * L**3 + s * V**2
    assert (
        leading(P, axes, (1, 1, 1, 2), 3)
        == (3 * L**2 - 2 * g) * (B * U + A * V) + 8 * L * U * V - 2 * T * L * g
    )
    assert leading(Gstar, axes, (1, 1, 1, 2), 5) == (B * U - A * V) * g * (g - 3 * L**2)
    assert leading(D, axes, (1, 1, 1, 2), 3) == A * L**3 + 2 * U * g
    assert (
        leading(P, axes, (1, 2, 0, 2), 4)
        == B * U * (3 * L**2 - 2 * g) + (C - B * theta) * U**2
    )
    assert leading(Gstar, axes, (1, 2, 0, 2), 7) == 4 * t0 * L * U**3
    assert leading(D, axes, (1, 2, 0, 2), 4) == 2 * U * g + theta * U**2
    R = ring.gen(11)
    N = 6 * U**3 + 2 * (1 + 4 * R) * U**2 + 5 * R * U + R
    assert N.subs({ia: 0}) == R
    assert N.subs({ia: fmpq(-1, 6)}) == (1 + 14 * R) / 36
    assert substitute(N, z=2 * U**2) == 4 * U**2 * (1 + 2 * U) ** 2
    print("D", index, "all three limits and boundary signs OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    check(2)
    check(1)
