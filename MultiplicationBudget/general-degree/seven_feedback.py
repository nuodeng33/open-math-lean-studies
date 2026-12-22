"""Exact tests of physical coefficients and parameter feedback, both signs of gamma."""

from fractions import Fraction as Q
from math import comb
from random import Random

from flint import fmpq
from flint import fmpq_poly as Poly

from seven_bounds import BOXES, ETA, B, C, D, box_data
from seven_cone import SLOTS


def qq(x):
    return fmpq(x.numerator, x.denominator)


def shifted(y):
    c = y[42] / 22
    gamma = y[41]
    p = [
        sum(comb(j, i) * (-c) ** (j - i) * y[2 * j] for j in range(i, 23))
        for i in range(23)
    ]
    q = [
        sum(comb(j, i) * (-c) ** (j - i) * y[2 * j + 1] / gamma for j in range(i, 21))
        for i in range(21)
    ]
    assert (p[22], p[21], q[20]) == (1, 0, 1)
    assert q[19] == y[39] / gamma - 20 * c
    return c, p, q


def feedback(mode, y, T, a):
    X = Poly([0, 1])
    c, p, q = shifted(y)
    g = y[41]
    Z = qq(T) * (X**2 + qq(c))
    U = qq(g * T * T / a) * X
    tau = g * g * T**3 / (a * a)
    rho = -c * tau * T
    xi = a * q[19] * T
    assert U * U == qq(tau) * Z + qq(rho)
    slots = [
        p[j // 2] * T ** (22 - j // 2)
        if j % 2 == 0
        else a * q[j // 2] * T ** (20 - j // 2)
        for j in SLOTS
    ]
    fy = qq(T**22) * Poly([qq(t) for t in y])
    basis = Z**22 + qq(a) * U * Z**20 + qq(xi) * U * Z**19
    for k, v in zip(SLOTS, slots):
        basis += qq(v) * Z ** (k // 2) * (U if k % 2 else 1)
    assert all(fy[i] == basis[i] for i in range(45) if i not in (0, 1, 2, 4))
    ctr, radii, bounds = box_data(mode)
    if mode:
        assert tau == 1 and bounds[0] < a < bounds[1]
        packet = [rho, xi, *slots]
        assert slots[0] == y[40] * T * T - 231 * rho * rho
    else:
        assert a == 1 and 0 < abs(xi) < ETA / C
        packet = [*slots, tau, rho]
    assert len(packet) == 38 and all(
        abs(t - b) <= r for t, b, r in zip(packet, ctr, radii)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = Random(2996)
    for case in range(120):
        mode = case % 6
        y = [Q(rng.randint(-8, 8), 8) for i in range(45)]
        y[44], y[43] = Q(1), Q(0)
        y[41] = Q(1 if case % 12 < 6 else -1)
        if mode:
            sign, q0, q1, p0, p1, a0, a1, t0, t1 = BOXES[mode - 1]
            y[42] = -sign * D * (q0 if case % 24 < 12 else q1)
            y[40] = D**2 * (p0 if case % 48 < 24 else p1)
            base = (a0 + a1) // 2
            b = Q(round(base ** (1 / 3) * 1000), 10000)
            T = b * b
            a = b**3
            omega = B if case % 96 < 48 else -B
        else:
            omega = Q(3 if case % 24 < 12 else -3)
            T = Q(1, 500) / omega
            a = Q(1)
        y[39] = y[41] * (omega + Q(10, 11) * y[42])
        feedback(mode, y, T, a)
    print("120 exact normalized substitutions and box containment checks passed")
