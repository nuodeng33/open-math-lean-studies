"""Exact finite checks for Notes 126 and 127. Python >= 3.10."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Use ordinary Python without -O.")

POINTS = range(16)
LABELS = [
    (15, 7, 12, 13), (9, 11, 13, 11), (10, 2, 11, 8),
    (12, 2, 8, 4), (12, 10, 4, 15), (11, 9, 15, 3),
    (11, 14, 3, 9), (5, 15, 9, 6), (4, 3, 6, 12),
]


def six(a):
    return {j for j in POINTS if ((j ^ a) < 4) != ((j ^ a) % 4 == 0)}


def sigma(r):
    return [(-1)**int(j in six(r)) for j in POINTS]


def signs(a, r, k):
    assert len(six(a) - six(r)) == 4 and k in six(a) - six(r)
    return [int(j in six(a))*(1 - 2*int(j in six(r) or j == k)) for j in POINTS]


def rankmod(matrix, p=101):
    pivots = {}
    for row in matrix:
        z = list(row)
        for i, v in pivots.items():
            z = [(a-z[i]*b) % p for a, b in zip(z, v)]
        i = next((j for j, b in enumerate(z) if b % p), None)
        if i is not None:
            pivots[i] = [(a*pow(z[i], -1, p)) % p for a in z]
    return len(pivots)


def dot(x, y):
    return sum(s*t for s, t in zip(x, y))


def labels():
    assert all(dot(sigma(i), sigma(j)) == 16*(i == j)
               for i, j in product(POINTS, repeat=2))
    W = []
    for a, r, i, j in LABELS:
        for k in (i, j):
            x = signs(a, r, k)
            assert sum(x) == 0 and dot(x, x) == 6
            assert dot(x, sigma(r)) == 4
            w = [2*t-y for t, y in zip(x, sigma(r))]
            W.append(w)
            # At a special parameter u, (Y_u, lambda) = -(x dot sigma(u))/4 + 2*[u=r].
            for u in POINTS:
                twice = -dot(x, sigma(u))//2 + 4*(u == r)
                assert twice in (-2, 0, 2)
                assert 3-twice > 0 and 6+twice > 0
    assert len(set(map(tuple, W))) == 18 and rankmod(W) == 16
    assert all(sum((-1)**i*x for i, x in enumerate(r)) == 0 for r in zip(*W))
    assert all(sum(w) == -4 and dot(w, w) == 24 for w in W)
    print("126 PASS. Weighted labels cancel, row rank 16 modulo 101.")
    return W


def wedge(X, Y):
    Z = {}
    for i, x in X.items():
        for j, y in Y.items():
            if i & j:
                continue
            sign = (-1)**sum((j & ((1 << k)-1)).bit_count()
                             for k in range(8) if i >> k & 1)
            Z[i | j] = Z.get(i | j, 0) + sign*x*y
    return Z


def pull(t):
    # At a=b=1, q = [[alpha, -conjugate(beta)], [beta, conjugate(alpha)]].
    a, b, c, d = t
    q = [(a, -b, -c, -d), (b, a, d, -c),
         (c, -d, a, b), (d, c, -b, a)]
    return [{1 << i: 1, **{16 << j: x for j, x in enumerate(row) if x}}
            for i, row in enumerate(q)]


def four_form(P):
    return wedge(wedge(P[0], P[1]), wedge(P[2], P[3]))


def columns(forms):
    return [[row.get(i, 0) for i in range(256) if i.bit_count() == 4] for row in forms]


def check():
    W = labels()
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    ts = [(0, 0, 0, 0)]
    ts.extend(tuple(s*x for x in e) for e in basis for s in (-1, 1))
    ts.extend(tuple(x+y for x, y in zip(e, f)) for e, f in combinations(basis, 2))
    ts.extend(tuple(2*x for x in e) for e in basis[:3])
    assert len(set(ts)) == 18
    rows = [pull(t) for t in ts]
    points = columns([four_form(P) for P in rows])
    assert rankmod(points) == 18
    old = []
    for i, j in combinations(range(4), 2):
        mixed = columns([wedge(wedge(P[i], P[j]), {48: 1, 192: 1}) for P in rows])
        old.append(list(map(sum, zip(*mixed))))
    assert rankmod(points + old) == 24
    hidden = [[sum((-1)**i * W[i][j]*p for i, p in enumerate(c))
               for c in zip(*points)] for j in POINTS]
    assert rankmod(hidden + old) == 22
    print("127 PASS. Unit metric test: ranks 18, 24, 22 modulo 101.")


if __name__ == "__main__":
    check()
