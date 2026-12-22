"""Exact volume refinement using only the two proved cone implications.
Python 3 standard library. No numerical seeds or third-party packages.
"""

from fractions import Fraction as Q
from math import comb

C = Q(109, 10)  # M_* <= C |Omega|
T = Q(433013, 500000)  # > sqrt(3/4)
K = Q(1, 9)  # remaining k range
SLOTS = [i for i in range(40, 2, -1) if i not in (39, 4)]
UNIT = 2**36


def shift(j, b, t, step):
    """Upper bounds in integer units for the shift's intercept and slope."""
    i = j // 2
    last = 18 if j % 2 else 20
    start = sum(comb(n, i) * b ** (n - i) for n in range(i + 1, last + 1))
    m = last + 2 - i
    head = (m - 1) * comb(last + 2, i) * b**m
    if j % 2:
        start += head * t * t
        slope = comb(19, i) * b ** (m - 1) * t * step
    else:
        start += head
        slope = 0
    return -(-UNIT * start // 1), -(-UNIT * slope // 1)


def radius_row(j, t, step, L, C):
    """Lower bound on the allowable coefficient radius, integer units."""
    m = (20 if j % 2 else 22) - j // 2
    fac = UNIT * (C * step) ** m / t ** (m - 2 * (j % 2))
    return [fac.numerator * i**m // fac.denominator for i in range(L)]


def cell(rows, k):
    """Unconditional success product P and sum G over all possible
    maximum rows other than row 42. Both rounded downward, in UNIT units.
    """
    P, G = UNIT, 0
    for w, lo, s0, s1 in rows:
        r = lo[k]
        s = s0 + (k + 1) * s1
        if r >= UNIT + s:
            G += w * P
            continue
        p = min(r, (UNIT + r - s) // 2)
        if p <= 0:
            return 0, 0
        anchor = UNIT // 2 if r >= UNIT else 0
        G = (G * p + w * anchor * P) // UNIT
        P = P * p // UNIT
    return P, G


def audit(N=24, M=24, L=288, *, C=C, T=T, K=K, A=Q(4, 3)):
    assert T * T * A > 1
    assert sum(44 - j for j in SLOTS) == 810
    assert all((20 if j % 2 else 22) - j // 2 >= 2 for j in SLOTS)
    step = K / L
    total = 0
    for n in range(1, N + 1):
        t = T * n / N
        radii = [radius_row(j, t, step, L, C) for j in SLOTS]
        # Deal with the last two terms of M_* uniformly over q <= 1.
        indices = [
            i
            for i in range(L)
            if (C * step * i) ** 3 >= t**7 and (C * step * i) ** 4 >= t**8 / 22
        ]
        losses = 812 * M * L * UNIT
        for m in range(1, M + 1):
            b = Q(m, 22 * M)
            rows = [(44 - j, r, *shift(j, b, t, step)) for j, r in zip(SLOTS, radii)]
            for k in indices:
                P, G = cell(rows, k)
                losses -= G
                if m == M:
                    losses -= 2 * M * P
        assert losses >= 0
        total += (n**3 - (n - 1) ** 3) * losses
    return 2 * T**3 * step * total / (3 * N**3 * 820 * M * UNIT)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    loss = audit()
    print("uncovered fraction upper bound", loss)
    print("exact coverage at least", float(100 - 100 * loss), "percent")
    assert loss < Q(3489, 100000)
    newer = audit(C=Q(1123, 100), T=Q(707107, 10**6), K=Q(1, 10), A=Q(2))
    print("signed-error uncovered upper bound", newer)
    print("signed-error coverage at least", float(100 - 100 * newer), "percent")
    assert newer < Q(17278, 10**6)
    print("PASS")
