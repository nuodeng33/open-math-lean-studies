"""Exact coefficient bounds for the two seven-product cones at degree 44."""

from fractions import Fraction as Q
from math import comb

from seven_cone import SLOTS, WEIGHTS

C = Q(109, 10)
A = Q(4, 3)
D = Q(303, 250)
B = Q(31, 200)
K = Q(1, 9)
ETA = Q(28, 1000)
# Sign of rho, interval in |Y42|/D, interval in Y40/D^2, then
# lower and upper bounds on a and T, given in thousandths.
BOXES = (
    (1, 0, 1, -1, 1, 10, 28, 46, 93),
    (-1, 0, Q(1, 2), -1, 1, 17, 32, 66, 101),
    (-1, Q(1, 2), Q(3, 4), -1, 1, 20, 35, 73, 108),
    (-1, Q(3, 4), 1, -1, 0, 20, 40, 73, 117),
    (-1, Q(3, 4), 1, 0, 1, 20, 40, 73, 117),
)


def shifted(j, d, a, b):
    i = j // 2
    if j % 2 == 0:
        return d ** (22 - i) * (
            sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 21))
            + (21 - i) * Q(comb(22, i), 22 ** (22 - i))
        )
    return d ** (20 - i) * (
        a * sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 19))
        + (19 - i) * Q(comb(20, i), 22 ** (20 - i))
    ) + b * comb(19, i) * (d / 22) ** (19 - i)


def estimates():
    assert A**2 < D**3
    v = [shifted(j, D, A, B) for j in SLOTS] + [Q(1), D / 22]
    assert all(x < (C * B) ** w for x, w in zip(v, WEIGHTS, strict=True))
    t = Q(867, 1000)
    assert t**2 * A > 1
    for j, w in zip(SLOTS, WEIGHTS[:36], strict=True):
        assert t**w * shifted(j, Q(1), t**-2, K / t) < (C * K) ** w
    assert t**7 < (C * K) ** 3 and t**8 / 22 < (C * K) ** 4
    active = [42, *SLOTS]
    assert len(set(active)) == 37 and sum(44 - j for j in active) == 812
    loss_sq = (Q(2, 3) * K * Q(812, 820)) ** 2 / A**3
    assert loss_sq < Q(477, 10000) ** 2
    print("Both rational comparisons passed. Uncovered fraction below 0.0477.")


def box_data(i):
    if i == 0:
        return [Q(0)] * 38, [ETA**w for w in WEIGHTS], None
    s, q0, q1, p0, p1, l, h, m, n = BOXES[i - 1]
    a0, a1, t0, t1 = [Q(k, 1000) for k in (l, h, m, n)]
    assert 0 < t0**3 < a0**2 < a1**2 < t1**3
    r0, r1 = D * q0 * t0 / 22, D * q1 * t1 / 22
    lo = D**2 * p0 * t1**2 - 231 * r1**2
    hi = D**2 * p1 * t1**2 - 231 * r0**2
    center = [Q(0)] * 38
    center[0] = s * (r1 + r0) / 2
    center[2] = (lo + hi) / 2
    eps = [(r1 - r0) / 2, B * a1 * t1, (hi - lo) / 2]
    assert SLOTS[0] == 40
    for j, w in zip(SLOTS[1:], WEIGHTS[1:36], strict=True):
        eps.append(shifted(j, D, A, B) * t1**w * (a1 if j % 2 else 1))
    assert len(eps) == 38
    return center, eps, (a0, a1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    estimates()
    for j in range(6):
        box_data(j)
