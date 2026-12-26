"""Exact one-parameter rank-five family for the fourteen-point pattern.

P and L below are in the parameter t. Constant terms come first. Use
t = (4+5u)/(8+8u), clear the quadratic and quartic denominators, and
remove the positive integer content of each row. The resulting integer
coefficient arrays agree with the tables in Fourteen.Limit.
The original prescribed nonzero entries then have strictly positive
coefficients. The sole exception among the prescribed zero entries is
row 16, column 13, positive from u = 0 up to u = 8 + 4 sqrt(5) and
vanishing there. No floating-point arithmetic is used.
"""
from fractions import Fraction
from math import comb, gcd
import json
import sys

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

labels = "XYZABCDEFzdUVW"
masks = [
    2203, 1131, 163, 781, 8485, 8741, 281, 1641, 2481, 2138,
    12962, 5666, 7362, 844, 340, 7764, 10516, 14980, 344, 10656,
]
t = (0, 1)
P = [
    [1, t, 1, -2, -4],
    [1, 1, 0, -2, -1],
    [0, 0, 1, 0, 0],
    [(1, 1), t, 1, (-2, 1), (-4, -1)],
    [1, 0, 1, 9, -4],
    [t, t, 1, (-2, -2), (-4, 2)],
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [(0, 1, 1), (0, 0, 1), (1, 1), (8, -6, -5), (-4, -2, 2)],
    [0, 0, 1, -2, 1],
    [1, 0, 0, -1, 1],
    [0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1],
    [0, (0, 1, -1), 1, -2, (-4, 6)],
]
L = [
    [1, 0, 3, 0, 1],
    [0, 3, (6, -3), 1, 1],
    [(0, 6), 0, 6, (-1, 3), 2],
    [t, 9, 0, t, (0, 2)],
    [(0, 0, 8, -4, -6), (40, -68, 0, 18), 0, (0, 4, -6), (0, 8, -12, -1, 3)],
    [(0, 0, 2), (10, -12), 0, (0, 1, -1), (0, 2, -2)],
    [(0, 1, 2, 3), (-11, 22, 33), (0, 8, -4, -6), (0, -1, 2, 3), (0, 0, 4, 6)],
    [0, 5, t, t, t],
    [(0, 2), 0, (4, -6), 0, (1, -1)],
    [0, 1, 4, 0, 1],
    [2, 0, 2, 1, 0],
    [1, 1, 2, 1, 0],
    [0, 0, 1, 0, 0],
    [0, (10, 1), 0, t, (0, 2)],
    [0, (4, 42, 2), 0, (0, 0, 4), (0, 0, 9)],
    [0, 1, 0, 0, 0],
    [(0, 0, 4), (4, -2, -6), 0, 0, (0, 0, 1)],
    [1, 0, 0, 0, 0],
    [0, (23, 35, 3), (4, -2, -3), (0, 2, 3), (1, 4, 6)],
    [4, 0, (4, -6), 0, 1],
]


def coefficients(x):
    return (x,) if isinstance(x, int) else x


def product(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def dot(v, w):
    r = [0] * 7
    for a, b in zip(v, w, strict=True):
        for i, c in enumerate(product(coefficients(a), coefficients(b))):
            r[i] += c
    return r


def transform(p, d):
    """Coefficients of (8+8u)^d p((4+5u)/(8+8u))."""
    assert len(p) <= d + 1
    z = [0] * (d + 1)
    for i, c in enumerate(p):
        for j in range(i + 1):
            a = c * 8 ** (d - i) * comb(i, j) * 4 ** (i - j) * 5 ** j
            for k in range(d - i + 1):
                z[j + k] += a * comb(d - i, k)
    return z


def table(rows, d):
    out = []
    for row in rows:
        raw = [transform(coefficients(x), d) for x in row]
        content = gcd(*(x for col in raw for x in col))
        assert content > 0
        out.append([[x // content for x in col] for col in raw])
    return out


def verify():
    assert len(P) == len(labels) == 14 and len(L) == len(masks) == 20
    assert all(len(row) == 5 for row in P + L)
    points, forms = table(P, 2), table(L, 4)
    A = [[dot(f, p) for p in points] for f in forms]
    basis = [labels.index(i) for i in "DEZUV"]
    for i, f in enumerate([17, 15, 12, 10, 16]):
        for j in range(i + 1, 5):
            assert not any(A[f][basis[j]])
        assert min(A[f][basis[i]]) > 0
    special = product(product([4, 5], [4, 1]), product([16, 16, -1], [1, 2, 1]))
    factor = Fraction(A[16][13][0], special[0])
    assert factor > 0 and A[16][13] == [factor * c for c in special]
    pos = []
    for i, row in enumerate(A):
        for j, p in enumerate(row):
            q = dot(L[i], P[j])
            if (i, j) == (16, 13):
                assert (masks[i] >> j) & 1
                assert q == product([0, 4, -6], [1, -1, -1]) + [0, 0]
            elif (masks[i] >> j) & 1:
                assert not any(p) and not any(q)
            else:
                assert min(p) > 0
                b = [Fraction(c, 8**6 * comb(6, k)) for k, c in enumerate(transform(q, 6))]
                assert min(b) > 0
                pos.extend(b)
    print("Rank 5 via the triangular submatrix on DEZUV.")
    print("Identically zero", 279-len(pos)//7, "strictly positive", len(pos)//7)
    print("Bounds for original positive entries on [1/2, 5/8]", min(pos), max(pos))
    print("Exception in u", A[16][13], "factor", factor)
    return dict(labels=labels, masks=masks, points=points, forms=forms,
                exceptional=[16, 13], order="ascending", slack=A)


if __name__ == "__main__":
    data = verify()
    if "--json" in sys.argv:
        with open("family14.json", "w", encoding="utf-8") as f:
            json.dump(data, f)
