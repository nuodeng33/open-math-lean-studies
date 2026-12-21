"""Exact local tests for LOCAL-FLAG and ENERGY, including degenerate lifts.

Each density is one half on each of two intervals in log2(degree).
On a unit-interval profile the intervals coincide. Thus 2**(4*overlap)
is a product of four rational endpoint ratios. The enlarged set of data
need not be attainable in one circuit. No test here proves an asymptotic.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import prod


@cache
def starts(v, h):
    if v > 2 * h:
        return (Fraction(v, 2),) * 2
    return Fraction(v*v, 4*h), Fraction(h)


@cache
def largest_overlap(z, a, v):
    if v == 1:  # the initial register has no density
        return Fraction(1)
    return max(
        prod(max(1, Fraction(min(z, v), max(p, q)))
             for p, q in product(starts(z, a), starts(v, h)))
        for h in range(v)
    )


def check(old, a, b, z, counts):
    hard = {d for d in old if 0 < d < b and a+d > z and a+d not in old}
    cost = {d: int(d > a) + int(d > b) + int(d in hard) for d in old if d}
    ell = sum(cost.values())
    threshold = min(b, z-a)
    assert ell >= sum(d > threshold for d in cost)
    assert threshold > 0 or ell >= len(cost)
    assert 2*sum(d > a for d in cost) <= ell
    counts["total"] += 1
    counts["z > a+b"] += z > a+b
    counts["z > 2a"] += z > 2*a
    counts["b = 0"] += b == 0
    if z <= a:
        return
    l, h = starts(z, a)
    assert l*h*4 == z*z and min(l, h) >= threshold
    occupied = set()
    for d in cost:
        w = a+d
        if d <= b and w > z and w in old:
            assert d not in occupied and w not in occupied
            occupied.update((d, w))
            assert cost[d] == 0 and cost[w] == 2
            assert largest_overlap(z, a, d)*largest_overlap(z, a, w) <= 16
            counts["collision pairs"] += 1
    for d in cost.keys() - occupied:
        assert largest_overlap(z, a, d) <= 4**cost[d]
    assert prod(largest_overlap(z, a, d) for d in cost) <= 4**ell


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    counts = Counter()
    for mask in range(1 << 9):
        old = {0, 1} | {j+2 for j in range(9) if (mask >> j) & 1}
        for b, a in combinations_with_replacement(sorted(old), 2):
            for z in range(2, 23):
                if z not in old and (a+b in old or z == a+b):
                    check(old, a, b, z, counts)
    for key, value in counts.items():
        print(key, value)
    assert counts["total"] == 100352 and counts["z > 2a"] == 67840
    print("All enlarged local tests passed.")
