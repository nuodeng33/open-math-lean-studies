"""Exact rank-five family for the thirteen-point pattern.

Only row 3, column 12 changes. The polynomials are listed in ascending
order in t, and the same reparametrization as in family14.py produces
the integer tables for Fourteen.ThirteenLimit.
"""
from fractions import Fraction
from math import comb
import json
import sys

from family14 import table, dot, transform, product

labels = "XYZABCDEFzUVW"
masks = [
    7812, 3668, 3266, 5396, 344, 5536, 4768, 281, 2633, 1457, 1179,
    2123, 163, 2595, 781, 4389, 4645, 1114, 2722, 844, 340,
]
P = [
    [1, (0, 1), 1, (0, 1), -3],
    [1, 1, 0, 2, (-4, 3)],
    [0, 0, 1, 0, 0],
    [(1, 1), (0, 1), 1, (0, 2), -3],
    [1, 0, 1, 0, 1],
    [(1, 1), (1, 1), (2, 2), 1, (-6, -3, 3)],
    [1, 0, 0, 3, 0],
    [0, 1, 0, 1, 0],
    [(2, 2), (0, 2), (4, 4), 0, (-6, 1)],
    [0, 0, 1, 4, -1],
    [0, 0, 0, 0, 1],
    [0, 0, 0, 1, 0],
    [0, (1, 0, -1), (4, 0, -4), (1, -1, -1), (-3, 0, 3)],
]
L = [
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0],
    [(0, -6, -9), (24, 34, 3), (0, 0, 1), (0, 2, 3), (0, 6, 8)],
    [(0, 2, -4), (-4, 0, 4), (0, 1), (4, 0, -4), 0],
    [(72, -43, -76, 48), (-1, 0, 1), (12, 1, -12), (1, 0, -1), (16, 1, -16)],
    [(0, -2, -3), (8, -2, -3), (0, 0, 3), (0, 2, 3), (0, 2)],
    [0, 2, (0, 1), 0, (0, 1)],
    [(0, -1), (-1, -1), (0, 1), (1, 1), 0],
    [-1, -1, 1, 1, 0],
    [0, (4, -3), (3, -4, 3), 0, 1],
    [(0, -1, 6), (-4, 2, 6), (3, 1, -6), (4, -2, -6), 1],
    [(2, -4, 3), (2, -3), (1, -1), 0, (1, -1)],
    [(0, -1), (13, -1), 0, (0, 1), (0, 4)],
    [(6, -6, -7, 6), (-1, 13, 1, -6), 0, (7, -6, -7, 6), 2],
    [(12, -12, -13, 12), (11, 1, -11), 0, (1, 0, -1), (4, 0, -4)],
    [-3, 1, 3, 1, 0],
    [(4, -3), 0, 1, 0, 1],
    [(0, -3), (15, 1), 0, (0, 1), (0, 4)],
    [(0, -6), (24, 3), 0, (0, 2), (0, 6)],
]


def verify():
    assert len(P) == len(labels) == 13 and len(L) == len(masks) == 21
    assert all(len(row) == 5 for row in P + L)
    points, forms = table(P, 2), table(L, 4)
    A = [[dot(f, p) for p in points] for f in forms]
    # The triangular minor is independent of the exceptional entry.
    basis = [labels.index(i) for i in "DEZVU"]
    for i, f in enumerate([0, 1, 2, 3, 18]):
        for j in range(i + 1, 5):
            assert not any(A[f][basis[j]])
        assert min(A[f][basis[i]]) > 0
    factor = [1, 4, 6, 4, 1]
    assert A[3][12] == product(factor, [16, 16, -1])
    pos = []
    for i, row in enumerate(A):
        for j, p in enumerate(row):
            q = dot(L[i], P[j])
            if (i, j) == (3, 12):
                assert (masks[i] >> j) & 1 and q == [1, -1, -1, 0, 0, 0, 0]
            elif (masks[i] >> j) & 1:
                assert not any(p) and not any(q)
            else:
                assert min(p) > 0
                b = [Fraction(c, 8**6 * comb(6, k)) for k, c in enumerate(transform(q, 6))]
                assert min(b) > 0
                pos.extend(b)
    print("Rank 5 via the triangular submatrix on DEZVU.")
    print("Identically zero", 272-len(pos)//7, "strictly positive", len(pos)//7)
    print("Bounds for original positive entries on [1/2, 5/8]", min(pos), max(pos))
    print("Exception in u", A[3][12], "factor", factor)
    return dict(labels=labels, masks=masks, points=points, forms=forms,
                exceptional=[3, 12], order="ascending", slack=A)


if __name__ == "__main__":
    data = verify()
    if "--json" in sys.argv:
        with open("family13.json", "w", encoding="utf-8") as f:
            json.dump(data, f)
