"""Exact finite checks for SWITCH-RADIAL-TRANSFERS.md.

These are tests of the cuts and inequalities, not long-time logistic simulations.
Run with python -B, without disabling assertions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def check_cuts(counts):
    # Traverse a rational unit-circle arc in both directions. A small
    # coordinate changes sign twice around a turning point. Every visit
    # to the transfer region contains unmarked steps.
    grid = []
    for t in range(1, 1000):
        grid.append((Q(1000**2 - t*t, 1000**2 + t*t),
                     Q(2000*t, 1000**2+t*t)))
    path = []
    for direction in (1, -1)*4:
        arc = grid[::direction]
        for p in arc:
            path.append((p[0], -p[1]))
        x, v = arc[-1]
        path.append((-x, -v) if x < v else (x, v))
        path.append((x, -v))
    for a, b in zip(path, path[1:]):
        assert sum(x*x for x in a) == 1
        assert max(abs(x-y) for x, y in zip(a, b)) <= Q(1, 100)
    marked = [(i % 17 != 0 and x*v < 0) for i, (x, v) in enumerate(path)]
    # Every truncated prefix can end in the middle of a transfer or with
    # a sign change. Only states strictly before the terminal count.
    for n in sorted({0, 1, len(path), *range(79, len(path), 349)}):
        begin, j = 0, 0
        while begin < n:
            assert path[begin][0]*path[begin][1] < 0
            assert abs(path[begin][j]) >= Q(7, 10)
            fall = next((k for k in range(begin, n)
                         if abs(path[k][j]) < Q(1, 3)), n)
            end = n
            if fall < n:
                a = max(k for k in range(begin, fall)
                        if abs(path[k][j]) >= Q(55, 100))
                b = next(k for k in range(a+1, fall)
                         if abs(path[k][j]) <= Q(45, 100))
                assert sum(abs(abs(path[k+1][j])-abs(path[k][j]))
                           for k in range(a+1, b)) >= Q(8, 100)
                end = next(k for k in range(a+1, b) if not marked[k])
                assert abs(path[end][1-j]) > Q(4, 5)
                counts["comparable resets"] += 1
            assert begin < end
            for k in range(begin, end):
                assert abs(path[k][j]) >= Q(1, 3)
                assert path[k][j]*path[begin][j] > 0
                if k+1 < n and path[k][1-j]*path[k+1][1-j] < 0:
                    counts["partner sign changes"] += 1
            begin, j = end, 1-j
        counts["cut horizons"] += 1


def check_equal_sign(counts):
    # Units with Z_-=1.  Negative contribution N>=ell.  Positive
    # contributions split into X (at most ell/4) and the other sites.
    ell = Q(1, 200)
    for ratio, neg, small, coeff, height in product(
            (1, 10, 1000, 10**8), (ell, 2*ell, 3*ell),
            (Q(0), ell/8, ell/4), range(26), (Q(1, 2), Q(1))):
        mass = coeff*ell/(8*ratio)
        g = small + mass*ratio*height - neg
        if abs(g) >= ell/4:
            counts["equal-sign gradient branch"] += 1
        else:
            assert mass >= ell/(2*ratio)
            # e_d >= x^2 mass^2, x >= A/3.
            assert 36*ratio**2*mass**2 >= 9*ell**2
            counts["equal-sign deep branch"] += 1


def check_clock(counts):
    rng = Random(303421)
    for H, scale, factor in product((1, 2, 8, 10**5), (1, 4, 91), (1, 9, 13)):
        S = factor*H**3
        gamma = Q(1, 100*H**2*scale)
        F = H**2*(S**4+gamma**-2)
        Fstar = H**14+H**2*gamma**-2
        assert H**2*S**2 <= F/H**2
        assert H**2*S**4 <= F <= factor**4*Fstar
        assert gamma**-2 <= F/H**2 and 1/F <= gamma
        counts["scale comparisons"] += 1
        # Truncated paths with revisits, including exact dyadic endpoints.
        levels = [rng.randrange(9) for _ in range(180)]
        levels[:4] = (8, 7, 8, 6)
        mags = [Q(H, 2**level) for level in levels]
        M = mags[0]
        delta = M*M/8
        d = []
        cumulative = Q(0)
        future_min = mags.copy()
        for k in range(len(mags)-2, -1, -1):
            future_min[k] = min(future_min[k+1], mags[k])
        for k, a in enumerate(mags):
            assert cumulative <= H**2*(a*a+delta)
            limit = H**2*(future_min[k]**2+delta)
            increment = min(a*a, (limit-cumulative)/(len(mags)-k))
            assert increment >= 0
            d.append(increment)
            cumulative += increment
        clock = Q(0)
        for level in set(levels):
            b = Q(H, 2**level)
            ids = [k for k, a in enumerate(mags) if b <= a < 2*b]
            assert sum(d[k] for k in ids) <= sum(d[:ids[-1]])+4*b*b
            shell = sum(d[k]/mags[k] for k in ids)
            assert shell <= 10*H**2*b
            clock += shell
            counts["dyadic last visits"] += 1
        assert clock == sum(y/a for y, a in zip(d, mags))
        assert clock <= 20*H**3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = Counter()
    check_cuts(counts)
    check_equal_sign(counts)
    check_clock(counts)
    assert all(counts.values())
    print(dict(counts))
