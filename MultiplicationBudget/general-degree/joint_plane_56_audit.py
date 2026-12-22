"""Direct integer and dual-number replay with gates six and seven in product form."""

import sys
from fractions import Fraction
from random import Random

if not __debug__:
    raise RuntimeError("enable assertions")


def add(a, b):
    c = a[:] + [0] * max(0, len(b) - len(a))
    for j, t in enumerate(b):
        c[j] += t
    return c


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, s in enumerate(a):
        for j, t in enumerate(b):
            c[i + j] += s * t
    return c


class Jet:
    def __init__(self, value, change=None):
        self.v = value
        self.d = [0] if change is None else change

    def __add__(self, y):
        return Jet(add(self.v, y.v), add(self.d, y.d))

    def __neg__(self):
        return Jet([-u for u in self.v], [-u for u in self.d])

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        return Jet(mul(self.v, y.v), add(mul(self.v, y.d), mul(self.d, y.v)))

    def reciprocal(self):
        assert len(self.v) == len(self.d) == 1
        r = Fraction(1, self.v[0])
        return Jet([r], [-r * r * self.d[0]])


def x(i):
    return Jet([0] * i + [1])


def direction(seed, j):
    z = [Jet([a], [int(i == j)]) for i, a in enumerate(seed)]

    def row(i, basis):
        return sum((z[i + k] * v for k, v in enumerate(basis)), Jet([0]))

    t = z[0]
    Q = (x(2) + t * x(1)) * x(2)
    C = x(3) + z[54] * x(6) + z[55] * x(5)
    H = x(10) - t * x(9) + row(1, [x(j) for j in (8, 7, 6, 5)])
    U = [C, Q, x(2), x(1)]
    T = (H + row(5, U)) * (Q + row(9, U[2:]))
    V = [H, *U]
    M = T + row(11, V)
    R = H + row(16, U)
    N = row(20, V)
    K = row(25, V)
    s = z[30]

    def pair(a):
        m, n = M + a * R, N + a * K
        return (m + n) * (m - n)

    plus, minus = pair(s), pair(-s)
    A = (plus + minus) * Jet([Fraction(1, 2)])
    B = (plus - minus) * (Jet([4]) * s).reciprocal()
    W = [B, T, *V, x(0)]
    F = A + row(31, W)
    G = A + row(39, W[:-1])
    Y = F * G + row(46, W)
    assert Y.v[55:] == [0, 1] and not any(Y.d[55:])
    assert all(v == int(v) for v in Y.d)
    return [int(v) for v in Y.d[5:55]]


def det(rows):
    a = [v.copy() for v in rows]
    prev = sign = 1
    n = len(a)
    for i in range(n - 1):
        if not a[i][i]:
            k = next((k for k in range(i + 1, n) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        d = a[i][i]
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                x = d * a[k][j] - a[i][j] * a[k][i]
                a[k][j], r = divmod(x, prev)
                assert not r
        prev = d
    return sign * a[-1][-1]


def sign(x):
    return (x > 0) - (x < 0)


def test(seed, index):
    t = seed[0]
    assert seed[49] == 0 and seed[30] == 1
    cols = [direction(seed, j) for j in range(49)]
    X5, X6 = [1, 0] + [0] * 48, [0, 1] + [0] * 48
    w5, w6 = direction(seed, 55), direction(seed, 54)

    def combine(a, b, f):
        return [x + f * y for x, y in zip(a, b)]

    U = [X5, combine(X6, X5, -2 * t), combine(X6, X5, 5 * t)]
    W = [w5, combine(w6, w5, -2 * t), combine(w6, w5, 5 * t)]

    def minor(pre, *v):
        # s is the positive square root of z30. Remove the derivative factor two.
        a = det(pre + list(v))
        assert not a % 2
        return a // 2

    a = [minor(cols, w) for w in W]
    b = [minor(cols, u) for u in U]
    c = [minor(cols[1:], w, u) for w, u in zip(W, U)]
    s = [minor(cols[1:], X5, u) for u in U]
    r = [Fraction(x, y) for x, y in zip(s, b)]
    p = [Fraction(x, y) for x, y in zip(a, b)]
    k = [Fraction(b[0] * x, y * y) for x, y in zip(c, b)]
    K = (p[1] - p[0]) / r[1]
    assert r[0] == 0 and p[2] == p[0] + K * r[2]
    assert (k[1] - k[0]) / r[1] - (k[2] - k[0]) / r[2] == K * (r[1] - r[2])
    middle = (k[2] - k[0]) / r[2] - K * r[2]
    vertex = -middle / (2 * K)
    value = k[0] - K * vertex**2
    assert value
    if index == 13:
        assert min(r[1:]) < vertex < max(r[1:]) and value * K < 0
    print("index", index, "a,b,c,s", a, b, c, s)
    print("K", K)
    print("sgn(k)", [sign(v) for v in k], "sgn(Kk)", [sign(K * v) for v in k])
    return K, k, (a, b, c, s)


if __name__ == "__main__":
    rng = Random(48)
    for i in range(14):
        z = [rng.randint(-2, 2) for _ in range(49)] + [0] * 7
        z[0] = z[30] = z[31] = 1
        z[39] = -1
        if i in [0, 2, 13]:
            K, k, cert = test(z, i)
            if "--compare" in sys.argv:
                from contextlib import redirect_stdout
                from io import StringIO

                from joint_plane_56 import check

                with redirect_stdout(StringIO()):
                    key, kk, _, cert2 = check(z[:49])
                assert cert == cert2 and key == K and k == kk
                print("All 12 determinants match.")
            if i == 0:
                assert k[1] * k[2] < 0
            elif i == 2:
                assert all(K * y < 0 for y in k)
            else:
                assert all(K * y > 0 for y in k)
    print("PASS")
