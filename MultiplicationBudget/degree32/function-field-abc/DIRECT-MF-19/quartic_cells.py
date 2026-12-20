"""Exact signs on rectangular parameter cells, shared by two quartic charts."""

import math
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb

from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


@lru_cache(8000)
def base(n, a, b):
    d = math.lcm(a.denominator, b.denominator)
    aa = int(a * d)
    bb = int(b * d)
    return fmpz_mat(
        [
            [
                sum(
                    comb(i, k) * aa ** (i - k) * bb**k * comb(n - i, j - k)
                    for k in range(min(i, j) + 1)
                )
                * d ** (n - i)
                for i in range(n + 1)
            ]
            for j in range(n + 1)
        ]
    )


def parameters(t, x, y):
    a = base(t[0].nrows() - 1, *x)
    b = base(t[0].ncols() - 1, *y).transpose()
    return fmpz_mat([(a * g * b).entries() for g in t])


def sg(v):
    if v[0] > 0:
        return 1 if all(i > 0 for i in v) else 0
    return -1 if all(i < 0 for i in v) else 0


def check(t, dr):
    v = base(t.nrows() - 1, *dr) * t
    return sg(v.entries())


def both(t, dr):
    u = base(t.nrows() - 1, *dr) * t
    m = u.ncols()
    w = u.entries()
    a = sg(w[:m])
    b = sg(w[-m:])
    return a * b == -1


def simple(t, dr):
    # Opposite signs on the two end faces and strict derivative sign everywhere.
    assert dr[0] < dr[1]
    if not both(t, dr):
        return False
    diff = fmpz_mat([[i * v for v in row] for i, row in enumerate(t.tolist()) if i > 0])
    return bool(check(diff, dr))


def sq(a, b):
    return Fr(a), Fr(b)


def halves(x):
    a, b = x
    c = (a + b) / 2
    return ((a, c), (c, b))


def cover(x, y, verify, limit):
    """Traverse both halves of both axes. Never inspect a numerical grid for coverage."""

    def rec(a, b, depth):
        ok = verify(a, b)
        if ok:
            return 1, depth
        if depth >= limit:
            raise ValueError((a, b))
        pieces = [rec(u, v, depth + 1) for u in halves(a) for v in halves(b)]
        return sum(n for n, h in pieces), max(h for n, h in pieces)

    return rec(x, y, 0)
