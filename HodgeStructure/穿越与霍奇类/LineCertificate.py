"""Exact arithmetic for the degree-two centre and the alternating estimate.
Run with Python 3.9+ (ordinary mode). No dependencies beyond the standard library.
The period, specialization and intersection arguments are separate from this check.
"""
from math import factorial, gcd, isqrt, prod


def det(a):
    """Fraction-free elimination. All pivots used below are nonzero."""
    g = [list(row) for row in a]
    n = len(g)
    prev = 1
    for k in range(n - 1):
        pivot = g[k][k]
        assert pivot != 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = pivot * g[i][j] - g[i][k] * g[k][j]
                assert v % prev == 0
                g[i][j] = v // prev
        prev = pivot
    return g[-1][-1]


def corank(a, p):
    n = len(a)
    g = [list(row) for row in a]
    i = 0
    for j in range(n):
        k = next((k for k in range(i, n) if g[k][j] % p), None)
        if k is None:
            continue
        g[k], g[i] = g[i], g[k]
        u = pow(g[i][j], -1, p)
        g[i] = [x * u % p for x in g[i]]
        for k in range(i + 1, n):
            t = g[k][j]
            g[k] = [(x - t * y) % p for x, y in zip(g[k], g[i])]
        i += 1
    return n - i


def gram(parts):
    n = 1 + sum(parts)
    g = [[0] * n for _ in range(n)]
    g[0][0] = 2
    begin = 1
    weights = []
    for size in parts:
        for i in range(begin, begin + size):
            g[i][0] = g[0][i] = 1
            g[i][i] = -2
            if i > begin:
                g[i][i - 1] = g[i - 1][i] = 1
        if size == 2:
            v = [0] * n
            v[begin:begin+2] = [2, 1]
            weights.append(v)
        begin += size
    return g, weights


def lower(num, den, c):
    """Minimum d in 1024*(c+2Z) with d >= 0 and (den*d)^2 >= num*c^2."""
    r = isqrt(num * c * c - 1) + 1
    step = den * 1024
    t = (r + step - 1) // step
    d = 1024 * (t + (c - t) % 2)
    assert (den * (d - 2048))**2 < num * c*c <= (den * d)**2
    assert (d - 1024 * c) % 2048 == 0
    return d


def main():
    parts = (1, 2, 2, 2, 3, 4, 4)
    g, ws = gram(parts)
    d = det(g)
    assert d == 180900 == 2**2 * 3**3 * 5**2 * 67
    assert 12*d == prod(k + 1 for k in parts) * (24 + sum(k*(k+1)*(k+2) for k in parts))
    lengths = {p: corank(g, p) for p in (2, 3, 5, 67)}
    assert lengths == {2: 1, 3: 3, 5: 2, 67: 1}
    assert len(ws) == 3
    for v in ws:
        w = [sum(x*y for x, y in zip(row, v)) for row in g]
        assert all(x % 3 == 0 for x in w)
        for u in ws:
            assert sum(x*y for x, y in zip(w, u)) == (-6 if v == u else 0)
    ratio = -8 * (d // 27)
    assert ratio == -53600 and ratio % 3 == 1
    print("det N", d, "lengths", lengths, "local quotient", ratio)

    m = [[1 - 2*g[i][j] for j in range(1, 19)] for i in range(1, 19)]
    assert all(abs(m[i][j]) == (5 if i == j else 1) for i in range(18) for j in range(18))
    assert all(det([row[:k] for row in m[:k]]) > 0 for k in range(1, 19))
    aa = [[-2*x for x in row] for row in m]
    assert det(aa) == 2**35 * d
    vol2 = det(aa) * 2 * 4 // 2
    assert vol2 == 2**37 * d
    assert all(4 * 6 * 5**k <= 5 * factorial(k + 3) for k in range(19))
    assert all(5 * 5**k <= factorial(k + 3) for k in range(3, 19))
    for s in (-1, 1):
        assert det([[5, s], [s, 5]]) == 24
        assert abs(5*5 - s*s) <= 4*6 and abs(5*s - s*5) <= 4*6
    for a, b in ((5, 4), (6, 5)):
        print("bound multiplier", (a, b), "floor", isqrt(vol2*b*b)//a,
              "first odd, even", [lower(vol2*b*b, a, c) for c in (1, 2)])
    assert 25 * vol2 == 36 * 2**36 * 251250
    assert lower(16*vol2, 5, 1) == 126143488
    assert lower(16*vol2, 5, 2) == 252286976
    assert lower(25*vol2, 6, 1) == 131400704
    assert lower(25*vol2, 6, 2) == 262799360
    path = [[3*(i == j) - (abs(i-j) == 1) for j in range(18)] for i in range(18)]
    assert det(path) == 39088169
    g0 = [[3*(i == j) - 2*(abs(i-j) == 1) + 1 for j in range(18)] for i in range(18)]
    minors = [det([[g0[i][j] for i in range(18) if i != a]
                   for j in range(18) if j != a]) for a in (0, 1)]
    assert det(g0) == -5920913 and minors == [-1392980, 1317040]
    assert gcd(det(g0), *minors) == 1
    print("degree four", det(path), "odd bad-prime test", det(g0), minors)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: the checks use assertions.")
    main()
