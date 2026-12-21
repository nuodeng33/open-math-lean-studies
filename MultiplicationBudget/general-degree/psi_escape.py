"""Exact transverse first jet of the two angular calculations in PSI-ESCAPE.md."""

import sympy as s

x = s.Symbol("x")


def p(a):
    if isinstance(a, s.Poly):
        return a
    return s.Poly(a, x, domain=s.QQ)


class D:
    def __init__(a, y, z=0):
        a.y = p(y)
        a.z = p(z)

    def __add__(a, b):
        b = wrap(b)
        return D(a.y + b.y, a.z + b.z)

    __radd__ = __add__

    def __neg__(a):
        return D(-a.y, -a.z)

    def __sub__(a, b):
        return a + -wrap(b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        b = wrap(b)
        return D(a.y * b.y, a.z * b.y + b.z * a.y)

    __rmul__ = __mul__

    def __pow__(a, b):
        if b == 0:
            return D(1)
        return D(a.y**b, a.z * b * a.y ** (b - 1))

    def __truediv__(a, b):
        b = wrap(b)
        assert b.y.degree() == 0 and b.z.degree() <= 0
        return a * D(1 / b.y.nth(0), -b.z.nth(0) / b.y.nth(0) ** 2)

    def __rtruediv__(a, b):
        return wrap(b) / a

    def __getitem__(a, j):
        return D(a.y.nth(j), a.z.nth(j))

    def positive(a, b):
        r = a.y.quo(b.y)
        z = (a.z * b.y - a.y * b.z).quo(b.y**2)
        return D(r - r.nth(0), z - z.nth(0))

    def res(a, b):
        def r(y, z):
            return y.rem(z).nth(z.degree() - 1) / z.LC()

        return D(r(a.y, b.y), r(a.z * b.y - a.y * b.z, b.y**2))

    def pair(a):
        return a.y.nth(0), a.z.nth(0)


def wrap(a):
    return a if isinstance(a, D) else D(a)


def eval1(omega, i):
    k, l, u, w, K, t = [D(b, int(j == i)) for j, b in enumerate([0, 0, 0, 0, 1, 0])]
    X = D(x)
    S = D(x**16 + x**13 + x**11)
    r = [1, 1, 0, 0, 0, 1, 1, 1, 0]
    R = D(
        sum(r[j] * x ** (15 - j) for j in range(len(r)))
        + sum(r[j] * x ** (15 - j - 3) for j in range(len(r)))
        + sum(r[j] * x ** (15 - j - 5) for j in range(len(r)))
    )
    Y = S**2 + R
    e = X**4 + u * X**2 + w * X
    L = X**4 + k * X**2 + l * X
    he = S.res(L * e**2)
    h = S.res(L**2 * e)
    gamma = (S.res(L * e) - omega * h) / he
    J = (L + omega) * (e + gamma)
    H = S.positive(J)
    G = H * J
    T = H * L
    mu = (Y.res(G) + K * (T * T).res(G)) / he
    delta = -mu / (2 * K)
    V = (Y - G * G + K * T * T - mu * H * T).positive(G) / 2
    F = Y - (G + V) ** 2 + K * (T + delta * H) ** 2
    Q = F.positive(H)
    M0 = Q.positive(L)
    B = Q - (L + delta) * M0
    rows = [
        t * (B[j] - L[j] * B[4]) - 2 * (omega - delta) * (e[j] - L[j]) for j in [2, 1]
    ]
    rows += [F.res(T), F.res(H)]
    m = t * M0 - 2 * e
    low = t * t * F - 2 * t * (G + V) - 1 - t * H * (L + delta) * m + m * m / (4 * K)
    low -= low[12] * T
    low -= low[8] * H
    rows += [low[3] - low[5], low[6], low[5], low[3]]
    return [r.pair() for r in rows]


def main():
    for w in (0, 1):
        r = [eval1(w, i) for i in range(6)]
        assert all([c for c, _ in row] == [0, 0, 0, 0, 0, 0, -1, -1] for row in r)
        J = s.Matrix([[b for _, b in row] for row in r]).T
        det = J[:5, :5].det()
        assert det == 9 * (2 * w + 1) ** 2
        deriv = J[5:, 5] - J[5:, :5] * J[:5, :5].inv() * J[:5, 5]
        assert deriv[0] == s.Rational(9, 2 * (2 * w + 1)) - 2
        print("omega", w, "det", det, "dY6/dt", deriv[0])


if __name__ == "__main__":
    main()
