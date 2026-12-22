"""Verify the seventh-pivot limit of history 47 and the quartic-root jets.
Run with assertions enabled, SymPy and python-flint. No numerical inversion.
"""

from random import Random

import sympy as sp
from flint import fmpq
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")


def exact47():
    x, t, u, a, d, m, b, l, nu = sp.symbols("x t u a d m b l nu")
    f, g, k, i, j = sp.symbols("f g k i j")
    T = (
        x**14
        + f * x**12
        + g * x**11
        + k * x**10
        + i * x**9
        + j * x**8
        + sp.Symbol("q6") * x**6
        + sp.Symbol("q3") * x**3
    )
    Q = x**4 + t * x**3
    C = x**8 + 2 * t * x**7 + m * x**6 + d * (x**5 + u * x**3)
    P = sp.div(T - nu * C, x**2 - 3 * t * x + l, x)[0].expand()
    z = {i: P.coeff(x, i) for i in range(3, 13)}
    assert z[12] == 1 and z[11] == 3 * t
    I = z[10] - m - 2 * t**2
    J = z[9] - d - m * t - 2 * t * I
    W = Q + I * x**2 + J * x
    E = sp.expand(P - W * C)

    def row(Z):
        return [Z.coeff(x, 6), Z.coeff(x, 5), Z.coeff(x, 3) - t * Z.coeff(x, 4)]

    det = sp.Matrix([row(sp.expand(v)) for v in [Q * W - C, x**2 * W, x * W]]).det()
    F = E.coeff(x, 7) - 2 * t * E.coeff(x, 8)
    assert sp.degree(E, x) <= 8
    p = d * z[7] - 2 * t * z[5]
    s = d * z[8] - z[5]
    G = d * z[6] - m * z[5] - a * p
    R = d * (z[3] - t * z[4] - u * z[5]) - b * p
    d0, n2, L = sp.symbols("d0 n2 L")
    sub = [
        (nu, -(l**3) + (-m + n2) * l**2),
        (d, -7 * t * l + 12 * t * m + d0),
        (l, L * m**2),
    ]

    def check(expr, degree, val):
        out = sp.Poly(sp.expand(expr.subs(sub)), m)
        assert out.degree() == degree and sp.expand(out.LC() - val) == 0

    A1 = d0 + 3 * f * t - g - 7 * t**3 + 7 * t * u + 21 * t / L
    A2 = f - 7 * a * t - n2 + 54 * t**2 - 1 / L
    A3 = -d0 + 11 * f * t + g - 14 * n2 * t + 420 * t**3 - 7 * t * u - 14 * t / L
    check(F, 2, L * A1)
    check(G, 6, -7 * L**3 * t * A2)
    check(R, 8, 7 * L**4 * t * A3)
    check(det, 4, 14 * L**2 * t)
    check(p, 6, -49 * L**3 * t**2)
    check(s, 5, 7 * L**2 * t)
    check(z[10], 2, -L)
    check(z[9], 2, -6 * L * t)
    assert (
        sp.expand(A1 - 14 * t * A2 + A3 - 49 * t * t * (2 * a - 7 * t) - 21 * t / L)
        == 0
    )
    print(
        "47: actual division, input solvability, scaled triangular solve and velocities PASS"
    )


x = Poly([0, 1])
one = x**0
eps = x**64
eps2 = x**128
axes = [x**i for i in range(15)]


def chart(z, L1, L2, H1, H2, alpha, beta):
    def co(i, V):
        return sum(z[i + k] * y for k, y in enumerate(V))

    Q = x**4 + z[0] * x**3
    L = x**5 + z[1] * x**3 + eps * L1 + eps2 * L2
    H = x**7 + z[2] * x**6 + z[3] * x**3 + eps * H1 + eps2 * H2
    T = x**14 + co(4, [axes[i] for i in [12, 11, 10, 9, 8, 6, 3]])
    U = [H, L, Q, x**2, x]
    V = [T, *U, one]

    def p(j):
        return (T + co(j, U)) * (T + co(j + 5, U))

    P = p(11)
    J = p(21) - P
    F = P + z[31] * J + co(32, V)
    G = P + z[39] * J + co(40, V)
    return F * G + co(47, [T, H]) + alpha * Q + beta * L


def row(Y, k):
    return [Y[k * 64 + j] for j in range(6, 55)]


def residual(Y, k, t, u):
    return Y[k * 64 + 3] - t * Y[k * 64 + 4] - u * Y[k * 64 + 5]


class Seed:
    def __init__(self, seed):
        r = Random(seed)
        z = [r.randint(-3, 3) for i in range(49)]
        z[0] = z[2] = z[31] = 1
        z[39] = 0
        assert z[11] + z[16] != z[21] + z[26]
        assert z[31] != z[39]
        z = list(map(fmpq, z))
        self.z = z
        self.t = t = z[0]
        self.u = u = z[1]
        self.a = a = z[2]
        self.L47 = fmpq(3) / (2 * a - 7 * t)
        self.L48 = fmpq(3) / (2 * a)
        self.L56 = -fmpq(1) / (2 * a)

        def hw(j):
            v = [one * y for y in z]
            v[j] += eps
            return chart(v, 0, 0, 0, 0, 0, 0)

        W = [hw(j) for j in range(49)]
        M = Mat([row(p, 1) for p in W])
        S = Mat(
            [[residual(p, 1, t, u), int(j == 0), int(j == 1)] for j, p in enumerate(W)]
        )
        self.inv = M.inv()
        self.C = self.inv * S

        def resp(L, H):
            p = chart([one * y for y in z], L, 0, H, 0, 0, 0)
            return (
                Mat([[residual(p, 1, t, u), 0, 0]]) - Mat([row(p, 1)]) * self.C
            ).tolist()[0]

        p, q, r = resp(0, x**8)
        v, w, d = resp(x**6, 0)
        v0, w0, d0 = [-a for a in self.C.tolist()[0]]
        self.alpha = lambda B: -(p + r * B) / q
        self.eq = Poly([q * v - p * w, q * (d + v0) - r * w - p * w0, q * d0 - r * w0])
        c, b, a = self.eq.coeffs()
        assert q * a
        self.disc = b * b - 4 * a * c
        v1 = z[11] + z[16]
        v2 = z[21] + z[26]
        self.delta = (
            (z[11] * z[16] + z[21] * z[26]) / 4
            - 3 * (v1**2 + v2**2) / 32
            + v1 * v2 / 16
        )
        assert z[0] == z[2] == z[31] == 1 and z[39] == 0 and self.delta

    # Second-order shifts of H in degree eight are immaterial at common zeros.
    def path(self, j):
        t = self.t
        if j == 49:
            return x**6, 0, -(x**8), 0
        if j == 48:
            L = self.L48
            return x**6, L * (x**8 + 2 * t * x**7), x**8, L * (x**10 - t * x**9)
        if j == 47:
            L = self.L47
            return x**6, L * (x**8 + 2 * t * x**7), x**8, L * (x**10 + 6 * t * x**9)
        if j == 56:
            return 0, 0, x**8, self.L56 * (x**10 - t * x**9)
        raise ValueError(j)

    def second(self, j, B):
        L, L2, H, H2 = self.path(j)
        z = self.z
        t = self.t
        u = self.u
        A = self.alpha(B)
        Y = chart([one * a for a in z], L, L2, H, H2, A, B)
        deriv = (-Mat([row(Y, 1)]) * self.inv).tolist()[0]
        v = [one * a + eps * d for a, d in zip(z, deriv)]
        Y = chart(v, L, L2, H, H2, A, B)
        Y = chart(v, L, L2, H, H2, A - Y[68] * eps, B - Y[69] * eps)
        assert not any(row(Y, 1)) and not (Y[68] or Y[69])
        if j == 56:
            assert Y[67] == 0
        mv = Mat([row(Y, 2)]) * self.C
        return residual(Y, 2, t, u) - mv[0, 0] - mv[0, 1] * A - mv[0, 2] * B

    def polys(self):
        ans = []
        for j in [47, 48, 49, 56]:
            p = sum(self.second(j, fmpq(k)) * p for k, p in enumerate(basis))
            assert p(4) == self.second(j, fmpq(4))
            ans.append(p % self.eq)
        return ans


def lag(k):
    X = Poly([0, 1])
    P = one
    for j in range(4):
        if j != k:
            P = P * (X - j) / fmpq(k - j)
    return P


basis = [lag(k) for k in range(4)]


# Bound a linear remainder at the unique root in [p,p+1].
def at_root(poly, eq, p):
    assert eq(p) * eq(p + 1) < 0 and poly.degree() <= 1
    return min(poly(p), poly(p + 1)), max(poly(p), poly(p + 1))


def bounds(q, pol, p):
    cm = []
    for e, r in zip(pol, [q.L47, q.L48, 0, q.L56], strict=True):
        if not r:
            assert at_root(e, q.eq, p)[0] > 0
            continue
        e = e / (2 * q.delta * r)
        lo, hi = at_root(e, q.eq, p)
        cm.append((int(lo.floor()), int(hi.ceil())))
    return cm


def test(seed, ps):
    q = Seed(seed)
    assert q.disc > 0 and q.delta < 0 and q.L47 < 0 and q.L48 > 0 and q.L56 < 0
    pol = q.polys()
    for p in ps:
        r, s, u = bounds(q, pol, p)
        print(
            "seed",
            seed,
            "beta in",
            (p, p + 1),
            "delta",
            q.delta,
            "47,48,56 zero-shift brackets",
            r,
            s,
            u,
            "49 positive",
        )
        if seed == 9:
            assert r[1] < s[0] and s[1] < u[0]
        elif seed == 0:
            assert s[1] < 0 < min(r[0], u[0])
        else:
            raise ValueError


if __name__ == "__main__":
    exact47()
    test(0, [-528, 430])
    test(9, [-819, -124])
    print("PASS")
