"""Only compares the certified VERTICAL-48 boxes with the exact 54,57 directions."""

from fractions import Fraction
from itertools import combinations, pairwise, product

if not __debug__:
    raise RuntimeError("enable assertions")
points = [
    (0, -1000),
    (-500, -1000),
    (-500, -3000),
    (858, 723),
    (634, -2700),
    (-14, -2927),
    (-53, -757),
]
intervals = []
for i, j in combinations(range(len(points)), 2):
    a, b = points[i]
    c, d = points[j]
    error = int(i >= 3) + int(j >= 3)
    if (i, j) == (1, 2):
        assert a == c and b != d and not error
        continue
    assert abs(c - a) > error
    ratios = [
        Fraction(d - b + s, c - a + t) for s, t in product((-error, error), repeat=2)
    ]
    intervals.append((min(ratios), max(ratios), str(i) + str(j)))

intervals.sort()
assert all(lhs[1] < rhs[0] for lhs, rhs in pairwise(intervals))
print(" ".join(i for a, b, i in intervals), "vertical 12")
print("PASS")
