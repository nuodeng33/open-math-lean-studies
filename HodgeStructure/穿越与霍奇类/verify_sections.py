"""Exact checks for notes 217, 224, 225. Standard library, no numerical LP."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def intersection(*divisors):
    # Coefficient of a^2 b^2 in the product of four classes.
    assert len(divisors) == 4
    total = 0
    for choices in product((0, 1), repeat=4):
        if sum(choices) != 2:
            continue
        v = 1
        for d, i in zip(divisors, choices):
            v *= d[i]
        total += v
    return total


def node_record(n, a, b):
    assert all(0 < i < n for i in a + b)
    h, x, y = (1, 1), (1, 0), (0, 1)
    c = tuple(n - i for i in a)
    d = tuple(n - i for i in b)
    nodes = intersection(a, b, c, d)
    zeta = (intersection(a, b, x, x) - intersection(a, b, x, y)
            + intersection(a, b, y, y))
    degree = intersection(a, b, h, h)
    assert zeta == (a[0] - a[1]) * (b[0] - b[1])
    assert nodes == (degree * n**2
                     - n * intersection(a, b, h, tuple(i + j for i, j in zip(a, b)))
                     + intersection(a, b, a, b))
    return degree, zeta, nodes


def check_nodes():
    assert node_record(6, (2, 2), (2, 2)) == (24, 0, 384)
    assert node_record(6, (1, 2), (2, 4)) == (26, 2, 384)
    assert node_record(9, (2, 6), (4, 4)) == (96, 0, 2560)
    assert node_record(9, (2, 4), (8, 2)) == (96, -12, 2560)
    for a, b, val in [((30, 30), (31, 16), 0), ((21, 12), (10, 70), -540)]:
        for n in (71, 72, 73):
            assert node_record(n, a, b) == (4230, val, 4230*n*n-222930*n+2880900)
    print('217: 384, 2560 and the three coefficients of the common node polynomial PASS')


edges = tuple(combinations(range(4), 2))
masks = range(1, 1 << len(edges))


def vertices(mask):
    return {v for i, edge in enumerate(edges) if mask >> i & 1 for v in edge}


def cost(mask, n):
    return 1 + n*len(vertices(mask)) + n*n*mask.bit_count()


def maximal(n, extra):
    family = [m for m in masks if cost(m, n) <= 1 + (3 + extra)*n + 3*n*n]
    return [a for a in family if not any(a != b and a & b == a for b in family)]


def check_segre():
    for n in range(1, 7):
        # Standard monomials on a union of coordinate surfaces.
        counts = {m: 0 for m in masks}
        for exponent in product(range(n+1), repeat=4):
            active = {v for v, e in enumerate(exponent) if e}
            support = sum(1 << i for i, edge in enumerate(edges) if active <= set(edge))
            for m in masks:
                counts[m] += int(bool(m & support))
        for m in masks:
            assert counts[m] == cost(m, n)
    for n in range(1, 101):
        for extra in (0, 1):
            assert maximal(n, extra) == maximal(1, extra)
    print('224: 63 nonempty families at N = 1..6, support thresholds at N = 1..100 PASS')


def upper_capture(menu, expected):
    # Witness that for this concrete menu some rational coordinate distribution
    # lets every option see at most the claimed fraction of the squared norm.
    for test in masks:
        c = max((item & test).bit_count() for item in menu)
        if Q(c, test.bit_count()) <= expected:
            return True
    return False


def lower_capture(menu, expected):
    # The uniform distribution on this menu captures the claimed fraction
    # against every target by averaging over all six squared coordinates.
    return all(Q(sum(item >> i & 1 for item in menu), len(menu)) >= expected
               for i in range(6))


def check_scores():
    for extra, expected in [(0, [0, 0, Q(1, 3), Q(1, 2)]), (1, [0, Q(1, 2)])]:
        pool = maximal(1, extra)
        assert len(pool) == (20 if extra else 7)
        trials = 0
        for j, val in enumerate(expected, start=1):
            menus = list(combinations(pool, j))
            trials += len(menus)
            assert len(menus) == comb(len(pool), j)
            assert all(upper_capture(menu, val) for menu in menus)
            assert any(lower_capture(menu, val) for menu in menus)
        # One lower bound for every larger menu via the uniform target.
        assert upper_capture(pool, Q(1, 2)) and max(m.bit_count() for m in pool) == 3
        print('225: maximal supports', len(pool), 'menus', trials, 'squared errors',
              ', '.join(str(1-v) for v in expected), 'PASS')


if __name__ == '__main__':
    check_nodes()
    check_segre()
    check_scores()
