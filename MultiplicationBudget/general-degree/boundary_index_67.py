"""Exact sanity checks for BOUNDARY-INDEX-67 and TWO-WAY-READOUT."""

from fractions import Fraction as F
from random import Random

rng = Random(865009)


def num():
    return F(rng.randrange(-7, 8))


class P(dict):
    def __missing__(self, j):
        return F(0)

    def __add__(self, other):
        q = P(self)
        for j, c in other.items():
            q[j] += c
        return q

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __mul__(self, other):
        if not isinstance(other, P):
            return P({j: c * other for j, c in self.items()})
        q = P()
        for i, a in self.items():
            for j, b in other.items():
                q[i + j] += a * b
        return q

    __rmul__ = __mul__


def X(j):
    return P({j: F(1)})


def head(p, n):
    assert p[n] == 1 and not p[n - 1]
    assert not any(i > n and p[i] for i in p)
    return (p[n - 2], p[n - 3], p[n - 5] - p[n - 2] * p[n - 3])


def combine(a, b, r, s):
    return tuple(r * x + s * y for x, y in zip(a, b))


def randpoly(*args):
    return sum((num() * a for a in args), P())


def runpivots(fun, pivots, n, wanted):
    z = [num() for _ in pivots]
    y = fun(*z)
    for i, (j, v) in enumerate(pivots):
        nxt = z.copy()
        step = F((i + 1) ** 2 + 1)
        nxt[i] += step
        new = fun(*nxt)
        assert (new - y)[j] == step * v
        assert not any(k > j and a for k, a in (new - y).items())
    assert head(y, n) == wanted


def check():
    one, x, x2, x4, x8 = map(X, [0, 1, 2, 4, 8])
    h = x8 + randpoly(*(X(i) for i in (1, 2, 3, 4, 5, 6)))
    l = x4 + randpoly(x, x2)
    z = h * l
    r = (h, x4, x2, x)
    m = z + randpoly(*r)
    v = z + randpoly(*r)
    w = z + randpoly(*r)
    f = z + randpoly(*r)
    spacing = F(rng.randrange(1, 8))
    f = f + (spacing + m[8] + v[8] - w[8] - f[8]) * h
    p = m * v
    g = (w * f - p) * (1 / spacing)
    assert g[20] == 1
    i = randpoly(z, h, x4)
    y32 = combine(head(h, 8), head(l, 4), 3, 2)
    y44 = combine(head(h, 8), head(l, 4), 4, 3)

    def seven(c, j12, j8, j4, j2, j1, j0, i2, i1, i0, w12, w8):
        j = j12 * z + j8 * h + j4 * x4 + j2 * x2 + j1 * x + j0 * one
        return (
            (p + c * g + i + i2 * x2 + i1 * x + i0 * one) * (g + j) + w12 * z + w8 * h
        )

    runpivots(
        seven,
        [(j, 1) for j in [40, 36, 32, 28, 26, 25, 24, 22, 21, 20, 12, 8]],
        44,
        y44,
    )
    tau = num()

    def sixC(j4, j2, j1, j0, i12, i8, w12, i2, i1, w8):
        return (
            (p + i12 * z + i8 * h + tau * x4 + i2 * x2 + i1 * x)
            * (h + j4 * x4 + j2 * x2 + j1 * x + j0 * one)
            + w12 * z
            + w8 * h
        )

    runpivots(sixC, [(j, 1) for j in [28, 26, 25, 24, 20, 16, 12, 10, 9, 8]], 32, y32)
    base = z + randpoly(h, x4, x, one)

    def sixB(d4, d2, d1, i12, p2, i4, i2, i1, w12, w8):
        return (
            (
                m * (h + d4 * x4 + d2 * x2 + d1 * x)
                + i12 * z
                + tau * h
                + i4 * x4
                + i2 * x2
                + i1 * x
            )
            * (base + p2 * x2)
            + w12 * z
            + w8 * h
        )

    runpivots(sixB, [(j, 1) for j in [28, 26, 25, 24, 22, 16, 14, 13, 12, 8]], 32, y32)
    a2, a3, a5 = y32
    gamma = num()
    d = a2 / 2 - h[6] - gamma
    e = a3 / 2 - h[5] - tau
    hA = h + (h[6] * h[5] + a5 / 2 + gamma * tau + d * e - h[3]) * X(3)
    zA = hA * (x4 + gamma * x2 + tau * x)
    phi = x4 + d * x2 + e * x
    mA = zA + randpoly(hA, x4, x2, x)
    qA = phi * mA
    kA = spacing * zA + randpoly(hA, x4)

    def sixA(c12, c8, c4, c2, c1, c0, k2, k1, w12, w8):
        a = qA + c12 * zA + c8 * hA + c4 * x4 + c2 * x2 + c1 * x + c0 * one
        b = kA + k2 * x2 + k1 * x
        return (a + b) * (a - b) + w12 * zA + w8 * hA

    runpivots(
        sixA,
        [(j, 2) for j in [28, 24, 20, 18, 17, 16]]
        + [(j, -2 * spacing) for j in [14, 13]]
        + [(12, 1), (8, 1)],
        32,
        y32,
    )
    for s, k, aa in [(3, 4, y44), (4, 3, y32)]:
        l2, l3 = aa[0] / (k - 1), aa[1] / (k - 1)
        p = combine(aa, (l2, l3, -l2 * l3), F(s, k), F(s - k, k))
        assert p == ((s - 1) * l2, (s - 1) * l3, aa[2] * s / k + (k - s) * l2 * l3 / k)


for _ in range(12):
    check()
print("12 exact coefficient cases for 7, 6A, 6B, 6C and both default heads passed")
for t in (14, 24):
    q = t + 3
    ray = (-1) ** 3 * (-1) ** t * (-1) ** (t - 1)
    top = (-1) ** q * (-1) ** q
    side = (-1) ** 3
    assert top + side * ray == 0 and ray == 1
    print("t", t, "default orientation", ray, "top", top, "side", side)
