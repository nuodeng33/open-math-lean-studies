"""B-FIFTEEN: exact Jacobian witness and separation of the BG Y15 cuts."""

import runpy
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path

from sympy import Matrix


@dataclass
class Dual:
    a: F
    x: F = F(0)
    y: F = F(0)

    def __add__(self, r):
        if isinstance(r, Dual):
            return Dual(self.a + r.a, self.x + r.x, self.y + r.y)
        return Dual(self.a + r, self.x, self.y)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.a, -self.x, -self.y)

    def __sub__(self, r):
        return self + (-r)

    def __rsub__(self, r):
        return r + (-self)

    def __mul__(self, r):
        if isinstance(r, Dual):
            return Dual(
                self.a * r.a, self.x * r.a + self.a * r.x, self.y * r.a + self.a * r.y
            )
        return Dual(self.a * r, self.x * r, self.y * r)

    __rmul__ = __mul__

    def __truediv__(self, r):
        if isinstance(r, Dual):
            v = self.a / r.a
            return Dual(v, (self.x - r.x * v) / r.a, (self.y - r.y * v) / r.a)
        return Dual(self.a / r, self.x / r, self.y / r)

    def __pow__(self, n):
        assert n >= 1
        z = self
        for _ in range(1, n):
            z = z * self
        return z


def product(*ps):
    out = [1]
    for a in ps:
        t = [0] * (len(a) + len(out) - 1)
        for i, c in enumerate(a):
            for j, d in enumerate(out):
                t[i + j] += c * d
        out = t
    return out


def plus(p, q):
    return [
        (p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
        for i in range(max(len(p), len(q)))
    ]


def div(a, b):
    # Monic, output descending quotient coefficients including the residue at index -1.
    z = []
    for i in range(len(a) - len(b) + 2):
        z.append(
            (a[len(a) - 1 - i] if i < len(a) else 0)
            - sum(b[-j - 1] * z[i - j] for j in range(1, min(len(b) - 1, i) + 1))
        )
    return z


def res(a, b):
    return div(a, b)[-1]


def calc(Y, a0=1, b0=1, detail=False):
    A, B = Dual(F(a0), F(1)), Dual(F(b0), F(0), F(1))
    k = (Y[30] - 3 * A) / 2
    ell = (Y[29] - 3 * B) / 2
    chi = (Y[27] - 6 * A * B - 6 * A * ell - 6 * B * k - 2 * k * ell) / 3
    h = chi - A * ell - B * k + 2 * k * ell
    p = A - 2 * k
    q = B - 2 * ell
    U = [0, B - ell, A - k, 0, 1]
    H = [0, 0, 0, chi, 0, B, A, 0, 1]
    x = [0, 1]
    x2 = [0, 0, 1]
    L = [0, ell, k, 0, 1]
    c = res(Y, product(H, H, L, L)) / (2 * h)
    J = [c, ell, k, 0, 1]
    for i in (4, 2, 1):
        H[i] = (Y[24 + i] - product(H, H, H, J, J)[24 + i]) / 3
    HJ = product(H, J)
    mu = [res(product(Y, test), product(HJ, HJ)) for test in (x, x2)]
    v = [0, mu[1] / 2, mu[0] / 2]
    P = plus(HJ, v)

    def m(test):
        return res(product(Y, test), product(P, P))

    R = -m(J)
    assert m([1]).a == m(x).a == m(x2).a == 0
    b = [-m(product(J, test)) for test in (U, x2, x)]
    Cz = [res(product(Y, J, J, J, test), product(P, P, P)) for test in (U, x2, x)]
    g0 = res(Y, P)
    if detail:
        return H, J, v, U, L, Cz
    return R, b, Cz, g0, h, p, q, mu


def solve(Y, a0=1, b0=1):
    for idx in (19, 18, 17, 15):
        R, b, C, g, h, p, q, mu = calc(Y, a0, b0)
        Z = [R] + [b[i] - [h, q, p][i] for i in range(3)]
        Y[idx] += Z[(19, 15, 17, 18).index(idx)].a
    R, b, C, g, h, p, q, mu = calc(Y, a0, b0)
    assert R.a == 0 and [i.a for i in b] == [h.a, q.a, p.a]
    uV = [b[1] - q * b[0] / h, b[2] - p * b[0] / h]
    CC = [C[1] - q * C[0] / h, C[2] - p * C[0] / h]
    D = Matrix([[R.x, R.y, 0]] + [[a.x, a.y, c.a] for a, c in zip(uV, CC)])
    return D, mu, g.a, C


def jet():
    from sympy import Rational as Q0
    from sympy import expand, symbols

    Y = [F(0)] * 33
    Y[32] = F(1)
    Y[30] = Y[29] = F(3)
    Y[27] = F(9)
    _, _mu, g, _ = solve(Y)
    H, J, v, U, L, C = calc(Y, detail=True)

    def tt(x):
        return Q0(x.a if isinstance(x, Dual) else x)

    H, J, v, U, L, C = [[tt(c) for c in row] for row in (H, J, v, U, L, C)]
    ep = symbols("eps")
    S = tt(g) * ep**3
    J[0] -= S / 2
    Z0 = Matrix([-1, 1, 1]) / 3
    D = Matrix([[6, 0, 0], [0, 0, -6], [0, -6, 0]])
    Z = Z0 - D.inv() * Matrix(C) * ep / 3
    zH = plus([ep * Z[0] * val for val in U], [0, ep * Z[2], ep * Z[1]])
    P = plus(product(plus(H, zH), J), plus(v, [c / ep for c in J]))
    P[0] += ep**-3

    def divide(a, b):
        out = []
        for i in range(len(a) - len(b) + 2):
            v = a[len(a) - 1 - i]
            for j in range(1, min(i + 1, len(b))):
                v -= b[-j - 1] * out[i - j]
            out.append(expand(v))
        return out

    Y = list(map(tt, Y))
    A = divide(Y, P)
    Q = A[-2::-1]
    V = divide(Q, P)
    assert expand(V[-1] - S) == 0
    D0 = [0] + [
        expand(c - S * (U[i] if i < len(U) else 0))
        for i, c in enumerate(V[-2::-1])
        if i
    ]

    # Q - D0(P + S D0)
    def sub(a, b):
        return [expand(c) for c in plus(a, [-v for v in b])]

    G = sub(Q, product(D0, plus(P, [S * v for v in D0])))
    GP = sub(G, product([G[12]], P))
    R = sub(GP, product(D0, [0, GP[9], GP[10]]))
    Svec = sub(P, product(D0, L))

    def low(f):
        return Matrix([expand(f[i] - f[8]) for i in (3, 5, 6)])

    r, s = low(R), low(Svec)

    def test(arr):
        for a in arr:
            assert (
                expand(a).as_leading_term(ep) == 0
                or expand(a).as_leading_term(ep).as_coeff_exponent(ep)[1] >= 2
            )

    test(2 * s / ep + D * Z)
    test(r - Matrix([1, 1, 1]) - ep * Matrix(C))
    test([R[7]])
    for i in (1, 2):
        test([2 * (s[i] * r[0] - s[0] * r[i]) / ep + 5 * ep * (C[i] - C[0]) / 3])
    print(
        "direct Laurent expansion of the original quotient: low-value and derivative comparison OK"
    )


def local():
    Y = [F(0)] * 33
    Y[32] = F(1)
    Y[29] = Y[30] = F(3)
    Y[27] = F(9)
    D, mu, g, C = solve(Y)
    assert (Y[19], Y[18], Y[17], Y[15]) == (
        F(-76, 3),
        F(-4993, 27),
        F(-1453, 27),
        F(-12455, 27),
    )
    assert [x.a for x in mu] == [F(60), F(140, 3)]
    assert [x.a for x in C] == [F(-116, 3), F(-62), F(-206, 3)]
    assert g == F(-913, 27)
    assert D.det() == F(40448200, 243)
    print("regular high wall, determinant", D.det())
    return Y


bcpath = Path(__file__).resolve().parents[1]
bcpath = bcpath / "J44BC" / "verify-transfer-protection.py"
BC = runpy.run_path(bcpath)
Q = BC["Q"]


def separate(Y, p=65521):
    f, s, t, d, j, jj, h, T, R, (_D0, _h0, _R0) = BC["solve"](Y)
    A, B = BC["A"], BC["B"]
    nmod_poly, nmod_mat, uny = BC["nmod_poly"], BC["nmod_mat"], BC["uny"]

    def md(v):
        return int(v.p) * pow(int(v.q), -1, p) % p

    def red(F):
        return nmod_poly(list(map(md, F.coeffs())), p)

    f, s, t = map(red, (f, s, t))
    assert f.degree() == 60 and f.gcd(f.derivative()).degree() == 0

    def invert(q):
        a, b, _c = q.xgcd(f)
        assert a == 1
        return b % f

    z = (t * invert(s)) % f

    def sub(g):
        x = nmod_poly([0], p)
        for i in range(g.degrees()[0], -1, -1):
            x = (x * z + red(uny(g, i))) % f
        return x

    assert not sub(d) and not sub(j)
    assert sub(T * jj).gcd(f) == 1
    U, V = 4 * A - Y[2], 4 * B - Y[3]
    n = 6 * (U**2 + V**2)
    assert sub(U * V * (h - 2 * U * V) * h * n).gcd(f) == 1
    v = (-sub(n * R + (h - 2 * U * V) * T) * invert(sub(n * h * h))) % f
    I = nmod_poly([1], p)
    rows = []
    for k in range(60):
        rows.append([int(I[i]) for i in range(60)])
        I = (I * v) % f
    w = nmod_mat(rows, p)
    g = w.det()
    assert int(g) == 10181
    print("degree", f.degree(), "separating determinant", g, "prime", p)


def cross():
    Y = local()
    labels = [Q(t.numerator, t.denominator) for t in Y[::-1]]
    assert [BC["evalAB"](p, 1, 1) for p in BC["build"](labels)] == [0, 0, 1, 12, 1]
    separate(BC["yu"]([0, 1, 0, 1] + [0] * 11 + [2]))


if __name__ == "__main__":
    cross()
    jet()
