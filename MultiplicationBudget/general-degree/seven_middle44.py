"""Verify all 11 adjoint boxes independently, importing only independent44."""

import json
from fractions import Fraction as F
from itertools import pairwise
from math import comb as choose
from pathlib import Path

from flint import ctx

from seven_independent44 import K, S, identity, verify, weight

D, U = F(159, 100), F(23, 100)
ranges = [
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


def tr(r, forward):
    A = identity(38)
    for i, j in enumerate(S, 2):
        n = j // 2
        if j & 1:
            A[i][1] = choose(19, n) * r ** (19 - n)
        for k, l in enumerate(S, 2):
            if l >= j and l % 2 == j % 2:
                A[i][k] = choose(l // 2, n) * r ** ((l - j) // 2)
    if forward:
        A[2][0] = -462 * r
    else:
        for i, row in enumerate(A):
            row[0] -= 462 * r * row[2]
    return A


def midrad(lo, hi):
    assert hi >= lo
    return ((lo + hi) / 2, (hi - lo) / 2)


def rect(rectangle):
    a, b, c, d, l, h = rectangle
    ds = (F(a, 100), F(b, 100))
    ps = (F(c, 100), F(d, 100))
    ss = (F(l, 10**5), F(h, 10**5))
    assert a < b and c < d and 0 < l < h

    def rho(xs):
        ends = [-y * t**2 / 22 for y in ds for t in xs]
        return min(ends), max(ends)

    r = midrad(*rho(ss))[0]
    A, B = tr(-r, True), tr(r, False)
    assert all(
        sum(p * q for p, q in zip(row, col)) == int(i == j)
        for i, row in enumerate(A)
        for j, col in enumerate(zip(*B))
    )

    def bounds(xs):
        l0, h0 = rho(xs)
        delta = max(abs(l0 - r), abs(h0 - r))
        hi = max(xs)
        om = hi**5 * U
        intervals = [midrad(l0, h0), (F(0), om)]
        for j in S:
            i = j // 2
            n = 20 if j & 1 else 22
            m = n - i
            if j == 40:
                poly40 = [t**4 * y * D**2 + 231 * r * r for t in xs for y in ps]
                intervals.append(midrad(min(poly40) - 231 * delta**2, max(poly40)))
                continue
            top = {m: choose(n, i), 0: -choose(n, i) * (-r) ** m}
            top[m] -= n * choose(n - 1, i)
            top[m - 1] = -n * r * choose(n - 1, i)
            c = top.pop(0)
            width = sum(abs(z) * delta**k for k, z in top.items())
            extra = sum(
                choose(l, i) * delta ** (l - i) * (D * hi * hi) ** (n - l)
                for l in range(i, n - 1)
            )
            if j & 1:
                offset = [t**3 * c for t in xs]
                extra = (2 * extra + width) * hi**3 + om * choose(19, i) * delta ** (
                    19 - i
                )
                intervals.append(midrad(min(offset) - extra, max(offset) + extra))
            else:
                intervals.append((c, extra + width))
        return tuple(zip(*intervals))

    p, e = bounds(ss)
    ends = [(sign, t, *bounds([t])) for sign, t in zip((1, -1), ss)]
    return p, e, B, ends


def major(j, d, a, b):
    i = j // 2
    n = 20 if j & 1 else 22
    x = d / 22
    top = choose(n, i) * (-x) ** (n - i) + n * x * choose(n - 1, i) * (-x) ** (
        n - 1 - i
    )
    raw = sum(choose(l, i) * x ** (l - i) * d ** (n - l) for l in range(i, n - 1))
    if j % 2 == 0:
        return abs(top) + raw
    return abs(top) + a * raw + b * choose(19, i) * x ** (19 - i)


def checks():
    t = F(708, 1000)
    assert D**3 > 4 and 2 * t * t > 1 and (K * U) ** 3 > 1 and (K * U) ** 4 > D / 22
    c = F(1, 10)
    assert (K * c) ** 3 > t**7 and (K * c) ** 4 > t**8 / 22
    for j in S:
        m = weight(j)
        assert major(j, D, 2, U) < (K * U) ** m
        assert major(j, F(1), t**-2, c / t) * t**m < (K * c) ** m
    assert sum(44 - i for i in S) + 2 == 812
    assert (F(2, 3) * c * F(812, 820)) ** 2 / 8 < F(234, 10000) ** 2
    xd = sorted({z for a, b, *_ in ranges for z in (a, b)})
    assert xd[0] == -159 and xd[-1] == 159
    for i, j in pairwise(xd):
        ps = sorted((c, d) for a, b, c, d, *_ in ranges if a <= i and b >= j)
        assert ps[0][0] == -100 and ps[-1][1] == 100
        for (_, u), (v, _) in pairwise(ps):
            assert u == v


def run(path):
    checks()
    records = json.loads((path / "adjoint-seeds.json").read_text())
    eta = F(31, 1000)
    e = [eta ** weight(j) for j in S] + [eta**3, eta**4]
    print("cone", end=" ", flush=True)
    verify(records[0], 0, [F(0)] * 38, e)
    for i, (rec, row) in enumerate(zip(records[1:], ranges, strict=True), 1):
        print("middle", i, end=" ", flush=True)
        verify(rec, 2, *rect(row))
    print("ALL MIDDLE AND CONE PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ctx.prec = 212
    run(Path(__file__).resolve().parent)
