"""Exact checks of PERSISTENT-MIXED-135.md, using only the standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


u = (135, -7, -10)
X = (1, 15, 3)
Y = (1, 5, 10)
projection = {(0, 0): (6160, 42), (0, 1): (6054, -84),
              (1, 0): (6395, 148), (1, 1): (6289, 22)}


def grid_checks(counts):
    for L in range(17, 101):
        strict, ties = [], []
        for p, c in product(range(L+1), range(1, L+1)):
            if p == c:
                continue
            point = (1, p, c)
            if dot(u, point) > 0:
                strict.append(point)
            elif dot(u, point) == 0:
                ties.append(point)
        assert set(ties) == {X, Y}
        assert max(x[1] for x in strict) == 17
        assert max(x[2] for x in strict) == 13
        assert all(x[2] < L for x in strict+ties)
        base = tuple(sum(x[d]*(1 if x[1] > x[2] else -1) for x in strict)
                     for d in range(3))
        assert base == (7, 455, -224) and dot(base, u) == 0
        gradients = {}
        for i, j in projection:
            k = tuple(a+i*b-j*c for a, b, c in zip(base, X, Y))
            assert k == tuple((42+i)*b-(35+j)*c for b, c in zip(X, Y))
            assert dot(k, u) == 0
            assert (dot(X, k), dot(Y, k)) == projection[i, j]
            gradients[i, j] = k
            counts["mask projections"] += 1
        for h, k in product(gradients.values(), repeat=2):
            assert dot(h, k) > 0
            counts["positive pair products"] += 1
        counts["lengths"] += 1


def transition_checks(counts):
    assert max(projection[0, j][0] for j in range(2)) == 6160
    assert min(projection[1, j][0] for j in range(2)) == 6289
    assert Q(6160, 6289) < 1
    assert 42*(-36)-(-35)*43 == -7
    assert 42*(-36)-(-36)*43 == 36
    for j, k in product(range(2), repeat=2):
        if k >= j:
            for r in [Q(1, 100), Q(1, 2), Q(999, 1000)]:
                assert all(a-r*b > 0 for a, b in zip(projection[1, j], projection[1, k]))
                counts["active-start increases"] += 1
    for t in [Q(k, 100) for k in range(1, 100)]:
        D, E = projection[0, 1]
        assert (t-1)*D < 0 < (t-1)*E
        counts["01 middle comparisons"] += 1
    # Use eta*sigma=1/10000 to illustrate the two strict step tests.
    h = Q(1, 10000)
    assert h*h*35*42 < 1
    assert (1+h*h*43*6396)/(1-h*h*35*42) < Q(148, 42)
    assert 84*Q(3, 4)**2 > 42
    assert 2*Q(4, 5)**4 == Q(512, 625)
    for q in [Q(1, 256*100**2)] + [Q(k, 1000) for k in range(1, 801)]:
        b, d = q*Q(99, 100), q*Q(101, 100)
        assert 0 < b < q < d < 1 and 2*d**6 < b**2
        counts["volume margins"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts = Counter()
    grid_checks(counts)
    transition_checks(counts)
    assert all(counts.values())
    print(dict(counts))
