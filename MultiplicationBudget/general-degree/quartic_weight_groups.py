"""Rational exponent checks for the quartic weight groups. No numerical boxes."""

from collections import defaultdict
from fractions import Fraction as Q


def groups(k):
    out = defaultdict(dict)
    for u in (1, 2, 3):
        for i in range(1, k - 1) if u < 3 else range(k - 2):
            d = Q(3 * (k - i), u) - 2
            assert d > 0 and u * d / 3 == k - i - Q(2 * u, 3)
            assert u not in out[d]
            out[d][u] = i
    assert sum(len(t) for t in out.values()) == 3 * k - 6
    pairs = []
    for d, entries in sorted(out.items()):
        if len(entries) > 1:
            assert (d + 2) % 3 == 0
        if 2 in entries and 3 in entries:
            pairs.append((entries[2], k - 2 - entries[3]))
        if d > 1:
            assert min(
                3 * d / (u * (d - e)) for e, old in out.items() if e < d for u in old
            ) == d / (d - 1)
        if 1 in entries:
            p = k - entries[1]
            assert d == 3 * p - 2
            D = 3 * p - 4
            assert 3 * p - 2 > D
            if p == 2:
                continue
            # Volume powers away from b=0 and at b=0. At b=0 integrate b^q.
            areas = [(Q(D, 2 * p - 4), -Q(1, 2)), (Q(D, D - 2), Q(1, D - 2))]
            if p > 4:
                areas.append((Q(D, p - 4), Q(p, p - 4)))
            assert min(a - 1 for a, b in areas) == Q(2, 3 * p - 6)
            assert min(a + b - 1 for a, b in areas) == Q(1, p - 2)
            assert Q(1, 2 * p - 3) < Q(1, p - 2)
    print(
        "k", k, "groups", len(out), "nonpure entries", 3 * k - 6, "joint (B,C)", pairs
    )
    return out


def rates():
    g = groups(8)
    assert len(g) == 14 and len(groups(11)) == 20
    early = [(d, u) for d, entries in g.items() if d <= 3 for u in entries]
    assert len(early) == 5 and min(d for d in g if d > 3) == 4
    # The scale bound (r/y)^(1/4) gives width r^a y^b.
    widths = {(d, u): (u * d / 12, Q(u, 3) - u * d / 12) for d, u in early}
    assert sum(b for (d, u), (a, b) in widths.items() if u == 3) == Q(3, 2)
    assert widths[1, 2] == (Q(1, 6), Q(1, 2))
    assert widths[Q(5, 2), 2] == (Q(5, 12), Q(1, 4))
    assert sum(max(0, a + 2 * b - 1) for a, b in widths.values()) == Q(5, 3)
    # Degree 44. With y = r^p and p>=1, test the three linear pieces.
    for p in (Q(1), Q(7, 4), Q(2), Q(3)):
        c1 = max(Q(1) + p, 0) / 2
        b9 = (Q(1) + p) / 3
        first = max(0, c1 - 1) + max(0, b9 - 1)
        a1 = min((1 + 2 * p) / 3, Q(3, 2))
        a2 = min((2 + p) / 3, 3 - p)
        second = max(0, a1 - 1) + max(0, a2 - 1)
        expected = p - 1 if p <= Q(7, 4) else Q(5, 2) - p if p <= 2 else (5 * p - 7) / 6
        assert max(first, second) == expected
    print("collar and tangent exponents passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rates()
