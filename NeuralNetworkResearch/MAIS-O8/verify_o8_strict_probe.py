"""Exact finite checks of strict-accuracy geometry; no GD limit is inferred."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

stats = Counter()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def check_grid(L, swap):
    B = 2*L+1
    xi = Q(1, 16*L*(2*L+3))
    assert Q(1, 2*L)-(2*L+4)*xi > Q(1, 4*L)
    assert 1-8*L*xi > Q(1, 4*L)
    assert Q(1, 4*L)-xi > (1+xi)/(8*L)
    grid = [(1, p, c) for p in range(int(swap), L+1)
            for c in range(int(not swap), L+1) if p != c]
    assert len(grid) == L*L
    X = (1, L, L-1)
    c0 = int(not swap)
    corner = (1, L, c0)
    left, up = (1, L-1, c0), (1, L, c0+1)
    assert all(x in grid and x[1] > x[2] for x in (corner, left, up, X, (1, 2, 1)))
    for x in grid:
        _, p, c = x
        assert dot(X, x) <= dot(X, X)
        if c > p:
            assert Q(2+c-p, 2)-Q(dot(X, x), dot(X, X)) >= Q(1, 2)
        elif x != X:
            assert Q(2*L-1, p+c)-1 > xi
        # Write every point as corner + nonnegative increments.
        assert x == tuple(t+(L-p)*(l-t)+(c-c0)*(u-t)
                          for t, l, u in zip(corner, left, up))
        assert L-p >= 0 and c >= c0 and 1+L-p+c-c0 <= B
        stats['oriented grid points'] += 1
    for u in product(range(-2, 3), repeat=3):
        if dot(u, corner) <= 0:
            continue
        m = max(dot(u, x) for x in grid if x[1] > x[2])
        assert -u[1] <= m and u[2] <= m
        assert max(dot(u, x) for x in grid) <= B*m
        stats['corner comparisons'] += 1


def check_probe(L):
    h = (L+1)//2
    q = 1+Q(1, h)
    # Set t=1 and use the extreme allowed signed intercepts.
    for b in [-1-Q(1, 16*h), 1+Q(1, 16*h)]:
        gap = 1-b/h
        assert gap >= 5*q/16
        for j in range(1, 65):
            z = Q(j, 8)
            assert max(0, q*z-gap) <= q*(z-Q(1, 8))
            stats['negative-depth gains'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for L in range(4, 33):
        check_grid(L, False)
        check_grid(L, True)
        check_probe(L)
    print(dict(stats))
