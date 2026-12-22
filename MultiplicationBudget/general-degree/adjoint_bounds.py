"""Exact external boxes for the degree-44 seven-product adjoint certificate."""

from fractions import Fraction as Q
from itertools import pairwise
from math import comb

from seven_bounds import shifted
from seven_cone import SLOTS, WEIGHTS

C = Q(1123, 100)
ETA = Q(31, 1000)
A = Q(2)
D = Q(159, 100)
B = Q(23, 100)
K = Q(1, 10)

# First four columns are 100 times endpoints of the Y42 and Y40/D^2 ranges.
# The last two columns are 100000 times the endpoints of the scale s.
RANGES = [
    (-159, -40, -100, 100, 20000, 30366),
    (-40, 30, -100, 100, 22894, 32075),
    (30, 55, -100, 100, 25198, 33322),
    (55, 95, -100, 0, 25713, 34760),
    (55, 95, 0, 100, 25713, 34760),
    (95, 125, -100, -28, 16134, 22572),
    (95, 125, -28, -5, 28439, 35569),
    (95, 125, -5, 100, 19574, 24933),
    (125, 159, -100, -5, 14422, 20801),
    (125, 159, -5, 100, 17100, 23513),
]


def constants():
    assert D**3 > A**2
    v = [shifted(j, D, A, B) for j in SLOTS] + [Q(1), D / 22]
    assert all(x < (C * B) ** w for x, w in zip(v, WEIGHTS, strict=True))
    t = Q(708, 1000)
    assert t**2 * A > 1
    for j, w in zip(SLOTS, WEIGHTS[:36], strict=True):
        assert t**w * shifted(j, Q(1), t**-2, K / t) < (C * K) ** w
    assert t**7 < (C * K) ** 3 and t**8 / 22 < (C * K) ** 4
    assert sum(44 - j for j in [42, *SLOTS]) == 812
    loss = (Q(2, 3) * K * Q(812, 820)) ** 2 / A**3
    assert loss < Q(234, 10000) ** 2
    # Every open cell between consecutive breakpoints lies in a listed
    # closed rectangle. Include its boundary in the check.
    ds = sorted({d for row in RANGES for d in row[:2]})
    ps = sorted({p for row in RANGES for p in row[2:4]})
    assert ds[0] == -100 * D and ds[-1] == 100 * D
    assert ps[0] == -100 and ps[-1] == 100
    for d0, d1 in pairwise(ds):
        for p0, p1 in pairwise(ps):
            assert any(
                i <= d0 and d1 <= j and u <= p0 and p1 <= v
                for i, j, u, v, _, _ in RANGES
            )
    print("Both rational comparisons and full rectangular cover passed.")


def transform(r):
    """Linear transformation of 38 external coordinates."""
    F = [[Q(i == j) for j in range(38)] for i in range(38)]
    for i, j in enumerate(SLOTS, 2):
        m = j // 2
        if j % 2:
            F[i][1] = comb(19, m) * r ** (19 - m)
        else:
            F[i][0] = -462 * comb(20, m) * r ** (21 - m)
        for k, l in enumerate(SLOTS, 2):
            if l >= j and (l - j) % 2 == 0:
                F[i][k] = comb(l // 2, m) * r ** ((l - j) // 2)
    return F


def region(mode):
    d0, d1, p0, p1, s0, s1 = RANGES[mode - 1]
    ds = [Q(d0, 100), Q(d1, 100)]
    ps = [Q(p0, 100), Q(p1, 100)]
    ss = [Q(s0, 100000), Q(s1, 100000)]
    assert 0 < ss[0] < ss[1] and ds[0] < ds[1] and ps[0] < ps[1]
    return ds, ps, ss


def window(mode, side=None):
    """Return center, radii, and the fixed translation for the whole box."""
    if mode == 0:
        return [Q(0)] * 38, [ETA**k for k in WEIGHTS], Q(0)
    ds, ps, ss = region(mode)
    whole = [-d * s**2 / 22 for d in ds for s in ss]
    r = (min(whole) + max(whole)) / 2
    if side is not None:
        ss = [ss[side]] * 2
    rho = [-d * s**2 / 22 for d in ds for s in ss]
    p = [Q(0)] * 38
    e = [Q(0)] * 38
    p[0] = (min(rho) + max(rho)) / 2
    e[0] = (max(rho) - min(rho)) / 2
    h = max(abs(t - r) for t in rho)
    a0, a1 = (s**3 for s in ss)
    T = ss[1] ** 2
    e[1] = B * ss[1] ** 5
    for i, j in enumerate(SLOTS, 2):
        m = j // 2
        odd = j % 2
        n = 20 if odd else 22
        k = n - m
        if j == 40:
            # Translation isolates the first variation of rho^2.
            raw = [p40 * D**2 * s**4 for p40 in ps for s in ss]
            p[i] = (min(raw) + max(raw) - 231 * h**2) / 2 + 231 * r**2
            e[i] = (max(raw) - min(raw) + 231 * h**2) / 2
            continue
        e[i] = sum(
            comb(l, m) * h ** (l - m) * (D * T) ** (n - l) for l in range(m, n - 1)
        )
        rest = comb(n, m) * ((k - 1) * h**k + k * abs(r) * h ** (k - 1))
        const = -comb(n, m) * (-r) ** k
        if odd:
            p[i] = const * (a0 + a1) / 2
            e[i] = (
                A * a1 * e[i]
                + a1 * rest
                + abs(const) * (a1 - a0) / 2
                + comb(19, m) * h ** (k - 1) * e[1]
            )
        else:
            p[i] = const
            e[i] += rest
    return p, e, r


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    constants()
    for i in range(1, 1 + len(RANGES)):
        p, e, r = window(i)
        assert all(x > 0 for x in e)
