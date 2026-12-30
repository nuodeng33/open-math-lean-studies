"""Finite exact checks, offline. No floating point or package dependencies."""

from itertools import product
from math import gcd, prod


def det(matrix):
    """Fraction-free elimination on an integer matrix."""
    a = [r[:] for r in matrix]
    sign, last = 1, 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            j = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                y = pivot * a[i][j] - a[i][k] * a[k][j]
                assert y % last == 0
                a[i][j] = y // last
        last = pivot
    return sign * a[-1][-1]


def odd_net(D, entries):
    a = [0] * (D // 2)
    for x, c in entries:
        x %= D
        if x:
            a[min(x, D - x) - 1] += c if 2 * x < D else -c
    return tuple(a)


def template(primes):
    D = prod(primes)
    B = []
    for eps in product([0, 1], repeat=len(primes)):
        x = next(x for x in range(D) if all(x % p == b for p, b in zip(primes, eps)))
        B.append((x, (-1)**eps.count(0)))
    for p in primes:
        assert not any(odd_net(D // p, B))
    assert sum(x * c for x, c in B) % D == 0
    H = [x for x in range(1, D, 3) if gcd(x, D) == 1]

    def signature(v):
        return sum(c * (D - 2 * ((v * x) % D)) for x, c in B if x)

    W = [[signature(u * v) for v in H] for u in H]
    assert det(W)
    print("D =", D, "invertible on", len(H), "odd coordinates")
    return B


def shift(x, j, sign):
    n = len(x)
    return tuple((sign ** ((a + j) // n)) * x[(a + j) % n] for a in range(n))


def multiply(x, y, sign):
    n = len(x)
    return tuple(sum(y[j] * shift(x, -j, sign)[i] for j in range(n)) for i in range(n))


def minimal_words(rows, sign):
    h = len(rows[0])
    words = [(m, n) for m in (1, -1) for n in range(h)]
    sol = []
    for w in product(words, repeat=3):
        v = [[m * x for x in shift(r, -n, sign)] for r, (m, n) in zip(rows, w)]
        if all(sum(coordinate) == 0 for coordinate in zip(*v)):
            sol.append(w)
    assert sol == [(w, w, w) for w in words]
    print(len(words) ** 3, "minimal words,", len(sol), "solutions")


def analyse(D, units, B, z, row, expected_w, expected_g):
    assert sum(row) % D == 0
    assert any(gcd(u, D) == 1 and row.count(u) > 1 for u in row)
    assert odd_net(D, ((a, 1) for a in row)) == odd_net(
        D, ((u * a, t * c) for u, t in zip(units, z) for a, c in B)
    )
    h01 = [sum((b * x) % D for x in row) // D - 1 for b in range(D)]
    assert min(h01[1:]) >= 2
    assert sum(h01[1:]) == expected_g
    assert [h01[-b] - h01[b] for b in units] == expected_w
    for b in range(1, D):
        if gcd(b, D) > 1:
            assert h01[b] == h01[-b]
    assert det([list(shift(z, -i, (-1 if D == 7 else 1))) for i in range(len(z))])


def examples():
    B = template([3, 5])
    z = [(2, 0, 0, 0), (-1, 2, 0, 1), (-1, -2, 0, -1)]
    data = [
        ([1, 1, 5, 5, 9, 9, 1, 14, 1, 14], [2, 2, 2, -2], 50),
        ([14, 7, 7, 13, 5, 5, 6, 3, 1, 14], [0, 2, -2, 4], 50),
        ([14, 8, 8, 2, 10, 10, 10, 10, 6, 12], [-2, -4, 0, -2], 46),
    ]
    for v, (row, w, g) in zip(z, data):
        analyse(15, (1, 7, 4, 13), B, v, row, w, g)
    assert multiply(z[1], (0, 1, 0, 0), 1) == (1, -1, 2, 0)
    minimal_words(z, 1)
    z = [(-9, 3, 0), (1, -5, 0), (8, 2, 0)]
    data = [
        ([6] * 9 + [3] * 3, [-6, 0, -6]),
        ([1] * 4 + [4] * 5 + [6] * 3, [0, -2, 4]),
        ([1] * 9 + [3] * 2 + [6], [6, 2, 2]),
    ]
    for v, (row, w) in zip(z, data):
        analyse(7, (1, 3, 2), [(1, 1)], v, row, w, 30)
    for u, v in [((1, 1, 0), (-1, 1, 2)), ((3, 0, 0), (2, 1, 5))]:
        assert all(a + b == 0 for a, b in zip(multiply(z[0], u, -1), multiply(z[1], v, -1)))
    minimal_words(z, -1)


def determinant_test():
    # L = 1, no curve positions. Enough evaluations for polynomial identity.
    for n in (4, 6, 8, 10, 16):
        for T in range(2 * n + 1):
            f = {0: 1 + T*T, -1: T, 1: T}
            for t in (-2, -1, 0, 1, 2):
                Q = det([[f.get(t - i + j, 0) for j in range(n)] for i in range(n)])
                rhs = sum(T ** (2*j) for j in range(n + 1)) if t == 0 else T**n if abs(t) == 1 else 0
                assert Q == rhs
    print("Single exterior position determinant checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not use -O for these checks.")
    examples()
    for primes in [[3, 7], [3, 11], [3, 13], [3, 17], [3, 5, 7], [3, 5, 11]]:
        template(primes)
    determinant_test()
