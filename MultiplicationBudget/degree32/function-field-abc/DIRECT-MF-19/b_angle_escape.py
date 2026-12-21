"""Exact mixed B angular limits for one flag escaping.
Needs b_angles, Python 3, SymPy, and python-flint 0.9.
Run with asserts enabled. Integer interpolation can take two minutes.
"""

import itertools
from math import comb, factorial

import b_angles as a
import sympy as s
from flint import arb, arb_poly, ctx
from flint import fmpz_poly as poly

z, b, x, r = s.symbols("z b x r")


def top():
    sp = s
    p, q, k, l, h, x, y, r, j, V, z, b, _T = sp.symbols("p q k l h x y r j V z b T")
    A = p + 2 * k
    B = q + 2 * l
    chi = h + A * l + B * k - 2 * k * l
    a = A + k
    b1 = B + l
    g = chi + A * l + B * k
    P = {
        0: 1,
        2: a,
        3: b1,
        4: 1,
        5: g,
        6: A + p * x,
        7: B + q * y,
        8: z,
        9: h * V + k * (q * y + B - l) + l * (p * x + A - k),
        10: p * r + k * z,
        11: q * j + l * z,
        12: b,
    }
    Y = {
        0: 1,
        2: A + 2 * a,
        3: B + 2 * b1,
        5: 2 * g + 2 * a * b1 + chi + 2 * a * B + 2 * b1 * A,
    }

    def ix(n):
        return n % 4 if n % 4 != 1 else 5

    def mul(A, B, n):
        return sp.expand(
            sum(
                a * B[n - i]
                for i, a in A.items()
                if n - i in B and ix(i) + ix(n - i) == ix(n)
            )
        )

    def div(Y, n):
        out = {}
        for i in range(n + 1):
            out[i] = sp.expand(Y.get(i, 0) - mul(P, out, i))
        return out

    Q = div(Y, 17)
    D = div(Q, 7)
    D.pop(1)
    e = sp.symbols("e")
    alpha = -2 * (V + e)
    D[4] -= alpha
    D[6] -= alpha * (A - k)
    D[7] -= alpha * (B - l)
    U = {}
    for i in (8, 10, 11, 12, 13, 14, 15, 17):
        U[i] = sp.expand(Q[i] - mul(P, D, i) - alpha * mul(D, D, i - 4))
    U1 = {i: v - U[8] * P.get(i - 8, 0) for i, v in U.items()}
    U2 = {i: sp.expand(v - mul({10: U1[10], 11: U1[11]}, D, i)) for i, v in U1.items()}
    L = {0: 1, 2: k, 3: l}
    C = {i: sp.expand(mul(D, L, i) - P[i]) for i in (4, 6, 7, 9)}
    U6, U5, U3 = [sp.factor(C[i] - a0 * C[4]) for i, a0 in zip((6, 7, 9), (A, B, chi))]
    V6, V5, V3 = [
        sp.factor(U2[i] - a0 * U2[12]) for i, a0 in zip((14, 15, 17), (A, B, chi))
    ]
    eq = V3 - l * V6 - k * V5
    eqs = [
        U6 + 3 * p * x,
        U5 + 3 * q * y,
        U3 - l * U6 - k * U5 + 3 * h * (V - 1) + 2 * h * e,
        U2[13] - h * (-2 * V**2 + 6 * V - 3) - 6 * p * q * x * y + 2 * e * h * (V - 1),
    ]
    for E0 in (V6, V5):
        eqs.append(E0 - E0.subs(e, 0).subs(V, V + e))
    eqs.append(
        eq
        - eq.subs(e, 0).subs(V, V + e)
        + 2 * e * h * (-4 * (V + e) ** 2 + 5 * (V + e) + 2 * z - 3)
    )
    assert all(sp.expand(v) == 0 for v in eqs)


def p_axis():
    P = {
        (0, 0): 1,
        (0, 2): -s.Rational(1, 8),
        (0, 3): 3,
        (0, 5): -s.Rational(1, 4),
        (1, 0): 1,
        (1, 2): x + s.Rational(1, 4),
        (1, 3): 2,
        (1, 4): -s.Rational(3, 8) * (x + s.Rational(5, 8)),
        (1, 5): x + s.Rational(1, 4),
        (1, 6): 1,
        (2, 0): z,
        (2, 2): r - 3 * z / 8,
        (2, 3): z,
        (3, 0): b,
    }
    ell = s.symbols("ell")
    P = {m: v * (ell if m[1] % 2 else 1) for m, v in P.items() if m[1] != 6}
    Y = {(0, 0): 1, (0, 3): 8 * ell}

    def mu(A, B, a, b):
        return s.expand(
            sum(v * B[a - i, b - k] for (i, k), v in A.items() if (a - i, b - k) in B)
        )

    def di(Y, n=6):
        out = {}
        for i in range(n + 1):
            for j in range(10):
                out[i, j] = s.expand(Y.get((i, j), 0) - mu(P, out, i, j))
        return out

    Q = di(Y)
    Psi = s.expand(
        mu(Q, {(i, j): v * s.Rational(i, 6) for (i, j), v in P.items()}, 6, 9)
    )
    D = {(i, j): v for (i, j), v in di(Q, 1).items() if 4 * i + j <= 7}
    V = s.symbols("V")
    for m, v in [((1, 0), 1), ((1, 2), s.Rational(5, 8)), ((1, 3), ell)]:
        D[m] += 2 * V * v

    def G(i, j):
        return s.expand(Q[i, j] - mu(P, D, i, j) + 2 * V * mu(D, D, i - 1, j))

    G12 = {(2, 0): G(2, 0), (1, 4): G(1, 4), (0, 8): G(0, 8)}

    def G1(i, j):
        return s.expand(G(i, j) - mu(G12, P, i, j))

    G10 = {(2, 2): G1(2, 2), (1, 6): G1(1, 6), (2, 3): G1(2, 3), (1, 7): G1(1, 7)}

    def G2(i, j):
        return s.expand(G1(i, j) - mu(G10, D, i, j))

    L = {(0, 0): 1, (0, 2): -s.Rational(3, 8), (0, 3): ell}

    def C1(i, j):
        return s.expand(mu(D, L, i, j) - P.get((i, j), 0))

    A6, A5, A3 = [
        s.expand(G2(2, n) - m * G2(2, 4))
        for n, m in [(6, s.Rational(1, 4)), (7, 2 * ell), (9, ell * s.Rational(1, 4))]
    ]
    C6, C5, C3 = [
        s.expand(C1(0, n) - m * C1(0, 4))
        for n, m in [(6, s.Rational(1, 4)), (7, 2 * ell), (9, ell * s.Rational(1, 4))]
    ]
    Psi = Psi.coeff(ell)
    A6, A5, A3, C6, C5, C3 = [
        f.coeff(ell, int(i % 3 != 0)) for i, f in enumerate((A6, A5, A3, C6, C5, C3))
    ]
    return Psi, G2(1, 9).coeff(ell), C5, C3 - C6 + 3 * C5 / 8, A5, A3 - A6 + 3 * A5 / 8


def q_axis():
    P = {
        (0, 0): 1,
        (0, 3): -s.Rational(1, 8),
        (1, 0): 1,
        (1, 3): x + s.Rational(1, 4),
        (1, 6): -s.Rational(3, 8) * (x + s.Rational(5, 8)),
        (2, 0): z,
        (2, 3): r - 3 * z / 8,
        (3, 0): b,
    }
    Y = {(0, 0): 1}

    def mu(A, B, a, b):
        return s.expand(
            sum(v * B[a - i, b - k] for (i, k), v in A.items() if (a - i, b - k) in B)
        )

    def di(Y, n=6):
        out = {}
        for i in range(n + 1):
            for j in range(10):
                out[i, j] = s.expand(Y.get((i, j), 0) - mu(P, out, i, j))
        return out

    Q = di(Y)
    Psi = s.expand(
        mu(Q, {(i, j): v * s.Rational(i, 6) for (i, j), v in P.items()}, 6, 9)
    )
    D = {(i, j): v for (i, j), v in di(Q, 1).items() if 4 * i + j <= 7}
    V = s.symbols("V")
    for m, v in [((1, 0), 1), ((1, 2), 0), ((1, 3), s.Rational(5, 8))]:
        D[m] += 2 * V * v

    def G(i, j):
        return s.expand(Q[i, j] - mu(P, D, i, j) + 2 * V * mu(D, D, i - 1, j))

    G12 = {(2, 0): G(2, 0), (1, 4): G(1, 4), (0, 8): G(0, 8)}

    def G1(i, j):
        return s.expand(G(i, j) - mu(G12, P, i, j))

    G10 = {(2, 2): G1(2, 2), (1, 6): G1(1, 6), (2, 3): G1(2, 3), (1, 7): G1(1, 7)}

    def G2(i, j):
        return s.expand(G1(i, j) - mu(G10, D, i, j))

    L = {(0, 0): 1, (0, 3): -s.Rational(3, 8)}

    def C1(i, j):
        return s.expand(mu(D, L, i, j) - P.get((i, j), 0))

    A6, _A5, A3 = [
        s.expand(G2(2, n) - m * G2(2, 4))
        for n, m in [(6, 0), (7, s.Rational(1, 4)), (9, 0)]
    ]
    C6, _C5, C3 = [
        s.expand(C1(0, n) - m * C1(0, 4))
        for n, m in [(6, 0), (7, s.Rational(1, 4)), (9, 0)]
    ]
    return Psi, G2(1, 9), C6, C3 + 3 * C6 / 8, A6, A3 + 3 * A6 / 8


top()
Psi = p_axis()[0]
V = s.symbols("V")
assert all(s.expand(l + m) == 0 for l, m in zip(p_axis(), q_axis()))
expect = (
    Psi,
    (9 * V - 12 * x - 8) / 128,
    s.Rational(3, 64),
    s.Rational(9, 256),
    (336 * V**2 - 456 * V - 768 * x**2 - 24 * z + 216) / 256,
    (156 * V**2 - 192 * V * x - 213 * V + 204 * x - 8 * z + 107) / 128,
)
assert all(s.expand(l - m) == 0 for l, m in zip(p_axis(), expect))
assert Psi.diff(b, b) == s.Rational(1, 128)
Z, B, _ = a.ctx0.gens()
D = a.dd
X = a.rr
R = a.fp(a.r1)
L = a.dl
H = a.fp(a.H * 7)
W = a.fp(a.R * 7)
P = s.Poly(3 * (256 * Psi), x, r, z, b, domain="ZZ")


def fo(P, n):
    return sum(
        int(c) * (X**i) * (R**j) * (D ** (n - i - j)) * (Z**k) * (B**v)
        for (i, j, k, v), c in P.terms()
    )


F = fo(P, 3) - 3 * L * D**3
Mx = a.fp(a.M[0, 0])
My = a.fp(a.M[1, 1])
Mz = a.fp(a.M[0, 1])
Fx = fo(P.diff(x), 2)
Fr = fo(P.diff(r), 2)
H1 = My * Fx - Mz * Fr
H2 = Mx * Fr - Mz * Fx


def col(T, n, weight=7):
    return [weight * D * T] + [
        7 * (D * T.derivative(i) - n * T * D.derivative(i)) for i in (0, 1)
    ]


def det(A, B, C):
    return sum(
        A[i] * (B[(i + 1) % 3] * C[(i + 2) % 3] - B[(i + 2) % 3] * C[(i + 1) % 3])
        for i in (0, 1, 2)
    )


t1, t2, t3, t4 = col(H, 0), col(W, 1), col(L, 0, 6), col(F, 3, 6)
N = 7 * det(t2, t3, t4)
Ne = 3 * D**3 * det(t2, t3, [-v for v in t1])
Nv = det(t2, [-v for v in t1], t4)
Nc = 7 * D * det([-v for v in t1], t3, t4)


def simplify(vals):
    d = vals[0]
    for v in vals[1:]:
        d = d.gcd(v)
    return [v // d for v in vals]


N, Ne, Nv, Nc = simplify([N, Ne, Nv, Nc])
assert 7 * det(t2, t3, t4) == 14406 * D**2 * N
J = Nv
d = Ne
bet = Nc
Q = (
    6 * bet * X**2 * D**2 * N
    + 6 * J * N * D**4
    - 3 * N**2 * D**4
    - 2 * J**2 * D**4
    + d * (20 * (J - N) * D**4 - 24 * X * N * D**3 - 2 * X * H1 * N)
)
F0 = -8 * J**3 + 20 * J**2 * N - 18 * J * N**2 + 5 * N**3
FF = F0 * D + (-4 * J**2 * N - 6 * J * N**2 + 6 * (Z + 1) * N**3) * X + 2 * J * N**2 * R
M5 = (
    (F0 * D + 2 * J * N**2 * R) * H1
    - 2 * J * N**2 * X * H2
    + 3
    * X
    * ((336 * J**2 - 456 * J * N + (216 - 24 * Z) * N**2) * D**2 - 768 * X**2 * N**2)
    * D
    * N
    + 12 * FF * D**3
)


def strip(A, k):
    A = A.primitive()[1]
    count = 0
    while (A % D).is_zero():
        A = A // D
        count += 1
    assert count == k
    return A


Q = strip(Q, 4)
M5 = strip(M5, 1)


def coeff(A, k):
    K = list(A.terms())
    out = []
    for j in range(A.degrees()[1 - k] + 1):
        r = [0] * (A.degrees()[k] + 1)
        for m, c in K:
            if m[1 - k] == j:
                r[m[k]] = c
        out.append(poly(r))
    return out


def maxdeg(A, B):
    m, n = len(A) - 1, len(B) - 1
    return min(
        (
            (
                n * max(100 * t.degree() + i * w for i, t in enumerate(A))
                + m * max(100 * t.degree() + i * w for i, t in enumerate(B))
                - w * m * n
            )
            // 100,
            w,
        )
        for w in range(500)
    )


def spec(A, z):
    return poly([v(z) for v in A])


def interp(A, B, shift=100):
    n = maxdeg(A, B)[0]
    m0 = -n // 2 + shift
    vals = []
    for i in range(n + 1):
        z0 = i + m0
        u, v = spec(A, z0), spec(B, z0)
        if v.degree() != len(B) - 1 and u.degree() != len(A) - 1:
            r = poly([0])[0]
        else:
            r = u.resultant(v)
            if u.degree() != len(A) - 1:
                r *= (-1) ** (
                    v.degree() * (len(A) - 1 - u.degree())
                ) * v.leading_coefficient() ** (len(A) - 1 - u.degree())
            if v.degree() != len(B) - 1:
                r *= u.leading_coefficient() ** (len(B) - 1 - v.degree())
        vals.append(r * comb(n, i) * (-1) ** (n - i))

    def merge(l, r):
        if r == l + 1:
            return poly([-l - m0, 1]), poly([vals[l]])
        mid = (l + r) // 2
        a, b = merge(l, mid)
        c, d = merge(mid, r)
        return a * c, b * c + a * d

    _U, V = merge(0, len(vals))
    f = factorial(n)
    assert all(v % f == 0 for v in V.coeffs())
    W = V // f

    for i in [-2000, 2000]:
        assert W(i) == spec(A, i).resultant(spec(B, i))
    return W


def variations(vs):
    a = [x > 0 for x in vs if x]
    return sum(x != y for x, y in itertools.pairwise(a))


def roots(poly0, bits=235):
    ctx.prec = 1600
    out = []

    def positive(P, i, j, sign, inv):
        cs = P.coeffs()
        assert cs[0] and P(1)
        changes = variations(poly(cs[::-1])(poly([1, 1])).coeffs())
        if not changes:
            return
        if changes == 1:
            f = arb_poly(cs)
            x = arb(0)
            y = arb(1)
            for _ in range(bits):
                m = (x + y) / 2
                fm = f(m)
                assert not fm.contains(0)
                if (fm > 0) == (cs[0] > 0):
                    x = m
                else:
                    y = m
            rt = (x.union(y) + i) / (2**j)
            if inv:
                rt = 1 / rt
            out.append(rt * sign)
            return
        l = poly([v << (len(cs) - k - 1) for k, v in enumerate(cs)])
        positive(l, 2 * i, j + 1, sign, inv)
        positive(l(poly([1, 1])), 2 * i + 1, j + 1, sign, inv)

    for sign in (1, -1):
        cs = [x * sign**j for j, x in enumerate(poly0.coeffs())]
        for inv in (0, 1):
            positive(poly(cs[::-1] if inv else cs), 0, 0, sign, inv)
    return sorted(out)


class table:
    def __init__(self, A):
        self.coef = [{} for i in range(A.degrees()[1] + 1)]
        for (m, n, _), c in A.terms():
            self.coef[n][m] = c

    def at(self, z):
        return arb_poly(
            [
                arb_poly([co.get(i, 0) for i in range(1 + max(co, default=0))])(z)
                for co in self.coef
            ]
        )


def form(var):
    z, b = var
    fv = lambda m: a.ev(m, z, b)
    n = fv(N)
    d = fv(Ne) / n
    v = fv(Nv) / n
    beta = fv(Nc) / n
    D0 = fv(D)
    x = fv(X) / D0
    r = fv(R) / D0
    y = x - d * fv(H1) / (3 * D0**3 * beta)
    j = r - d * fv(H2) / (3 * D0**3 * beta)
    F = (
        -8 * v**3
        + 20 * v**2
        - 18 * v
        + 5
        + (-4 * v**2 - 6 * v + 6 * z + 6) * x
        + 2 * v * r
    )
    E = (
        -16 * v**3
        + 34 * v**2
        + (6 * z - 24) * v
        - 6 * z
        + 5
        + beta
        * (
            -16 * v**3
            + 20 * v**2 * (x + y + 2)
            + 2 * v * (j + r)
            - 24 * v * x * y
            - 36 * v * (x + y + 1)
            + 18 * x * y
            + 15 * (x + y)
            + 10
        )
    )
    E += d * (320 * v**2 - 384 * v * x - 436 * v + 408 * x - 20 * z + 220)
    M3 = x * E - (v - 1 - 10 * d / 3) * F
    return fv, n, d, v, beta, D0, x, r, y, j, M3


def detn(mat):
    if len(mat) == 1:
        return mat[0][0]
    return sum(
        (-1) ** i * val * detn([row[:i] + row[i + 1 :] for row in mat[1:]])
        for i, val in enumerate(mat[0])
    )


def resultant(f, g, m, n):
    def shift(c, k, n):
        return [*([arb(0)] * k), *c, *([arb(0)] * (n - k - 1))]

    return detn(
        [shift([f[i] for i in range(m + 1)], j, n) for j in range(n)]
        + [shift([g[i] for i in range(n + 1)], j, m) for j in range(m)]
    )


def column_solve(cols, dep):
    mat = list(zip(*cols))
    mat = [list(i) for i in mat]
    den = detn(mat)
    if den.contains(0):
        return
    vals = []
    for k in range(len(cols)):
        cc = list(cols)
        cc[k] = dep
        vals.append(detn([list(i) for i in zip(*cc)]) / den)
    return vals


def step(z0, b0):
    fv = lambda v: a.ev(v, z0, b0)
    de = fv(D)
    x = fv(X) / de
    r = fv(R) / de
    assert not de.contains(0)
    f = [fv(v) for v in t1]
    c = [fv(v) / de for v in t2]
    j = [7 * fv(v) for v in t3]
    e = [7 * fv(v) / (3 * de**3) for v in t4]
    for rows in itertools.combinations(range(3), 2):
        for unk in range(2):
            v = arb_poly([0, 1])
            d = arb_poly([0, 1])

            def idx(arr, rows=rows):
                return [arr[i] for i in rows]

            cols = [idx(c), idx(e if unk == 0 else j)]
            con = column_solve(cols, idx(f))
            lin = column_solve(cols, idx(j if unk == 0 else e))
            if not con:
                continue
            beta = arb_poly([-con[0], -lin[0]])
            val = arb_poly([-con[1], -lin[1]])
            if unk == 0:
                d = val
            else:
                v = val
            Q = (
                6 * beta * x**2
                + 6 * v
                - 3
                - 2 * v**2
                + d * (20 * (v - 1) - 24 * x - 2 * x * fv(H1) / de**3)
            )
            pf = -8 * v**3 + 20 * v**2 - 18 * v + 5
            ff = pf + (-4 * v**2 - 6 * v + 6 * z0 + 6) * x + 2 * v * r
            M = (
                ((pf + 2 * v * r) * fv(H1) - 2 * v * x * fv(H2)) * (1 / (3 * de**3))
                + x * (336 * v**2 - 456 * v - 768 * x**2 - 24 * z0 + 216)
                + 4 * ff
            )
            res = resultant(Q, M, 2, 3)
            if not res.contains(0):
                return True
            for i in range(3):
                eq = beta * c[i] + j[i] * v + e[i] * d + f[i]
                if not resultant(Q, eq, 2, 1).contains(0) or not resultant(
                    M, eq, 3, 1
                ).contains(0):
                    return True
    return False


def rankone():
    (z0,) = a.re(a.op(a.fp(a.a3)))
    b0 = -z0 * z0 / 2 + 2 * z0 - a.fl.arb(5) / 6
    r0 = 3 * z0 / 8

    def fv(v):
        return a.ev(v, z0, b0)

    def val(poly, x0):
        return sum(
            int(c) * x0**i * r0**j * z0**k * b0**v for (i, j, k, v), c in poly.terms()
        )

    A = val(P.diff(x), arb(0))
    B = val(P.diff(x), arb(1))
    C = val(P.diff(x), arb(-1))
    lin = (B - C) / 2
    quad = (B + C) / 2 - A
    detq = lin**2 - 4 * quad * A
    assert detq > 0
    g1 = a.fp(a.g[0].cancel())
    g2 = a.fp(a.g[1].cancel())
    r1 = a.fp(7 * a.R0)
    for sign in [-1, 1]:
        x0 = (-lin + sign * detq.sqrt()) / (2 * quad)
        rr = -val(P.diff(r), x0) / (3 * fv(My))
        rows = []
        for idx in [None, 0, 1]:
            f = lambda v, idx=idx: fv(v if idx is None else v.derivative(idx))
            m = 7 if idx is None else 1
            n = 6 if idx is None else 1
            psi = val(P if idx is None else P.diff([z, b][idx]), x0) / 3 - f(L)
            H0 = m * f(H) / 7
            J0 = n * f(L)
            B0 = m * (f(r1) / 7 + x0 * f(g1) + r0 * f(g2))
            Y0 = m * (f(g1) + x0 * f(Mx) + r0 * f(Mz))
            R0 = m * (f(g2) + x0 * f(Mz) + r0 * f(My))
            D0 = n * psi + R0 * rr
            rows.append([B0 + r0 * R0, Y0, D0, H0, J0])
        cols = list(zip(*rows))
        con = column_solve(cols[:3], cols[3])
        slope = column_solve(cols[:3], cols[4])
        assert con and slope
        beta, yy, d = [arb_poly([-u, -v]) for u, v in zip(con, slope)]
        vv = arb_poly([0, 1])
        jj = r0 * beta + rr * d
        Q = 6 * yy * x0 + 6 * vv - 3 - 2 * vv**2 + d * (20 * (vv - 1) - 24 * x0)
        f0 = -8 * vv**3 + 20 * vv**2 - 18 * vv + 5
        f1 = -4 * vv**2 - 6 * vv + 6 * z0 + 6
        M = x0 * (
            beta * f0
            + yy * f1
            + 2 * vv * jj
            + d * (336 * vv**2 - 456 * vv - 768 * x0**2 - 24 * z0 + 216)
        ) - (yy - 4 * d) * (f0 + f1 * x0 + 2 * vv * r0)
        assert not resultant(Q, M, 2, 4).contains(0)


def project(k):
    v = interp(coeff(Q, k), coeff(M5, k))
    return {m: ff for ff, m in v.factor_squarefree()[1]}


def checks(projections):
    for pr in projections:
        assert {m: v.degree() for m, v in pr.items()} == {
            1: 691,
            3: 144,
            6: 115,
            12: 1,
            128: 3,
            134: 6,
        }
        assert pr[12][0] == 0
    p0 = projections[0]
    assert p0[1].gcd(coeff(Q, 0)[-1]).degree() == 0
    assert p0[128] == a.op(a.fp(a.a3))
    assert (
        a.op(a.fp(s.resultant(a.a3, 6 * (a.b0 - a.b3), a.z)), 1) % projections[1][128]
    ).is_zero()
    U = interp(coeff(N, 0), coeff(Nv, 0))
    assert (U % p0[3]).is_zero() and p0[3].gcd(U.derivative()).degree() == 0
    assert p0[3].gcd(coeff(N, 0)[-1]).degree() == 0
    assert p0[3].gcd(interp(coeff(D, 0), coeff(N, 0))).degree() == 0

    def options(pr):
        out = []
        for n, v in pr.items():
            vals = roots(v, 420) if n != 12 else [arb(0)]
            assert len(vals) == {1: 51, 3: 16, 6: 11, 12: 1, 128: 1, 134: 0}[n]
            out.extend([(x, n) for x in vals])
        return out

    xs, bs = map(options, projections)
    ctx.prec = 500
    T1, T2 = table(Q), table(M5)
    Qz, Qb, Mz, Mb = [v.derivative(i) for v in (Q, M5) for i in (0, 1)]
    out = qout = 0
    for x0, k in xs:
        f, g = T1.at(x0), T2.at(x0)
        bb = [(b, n) for b, n in bs if f(b).contains(0) and g(b).contains(0)]
        assert len(bb) == 1
        b0, n0 = bb[0]
        assert n0 == k
        if k == 1:
            fv, n, d, v, beta, D0, x, _r0, _y, _j, M3 = form((x0, b0))
            for u in [n, d, v, v - d, beta, D0, x, M3, 5 * beta - 8]:
                a.si(u)
            J2 = fv(Qz) * fv(Mb) - fv(Qb) * fv(Mz)
            con = a.si((5 * beta - 8) * d * M3 * x * J2)
            out += con
            qout -= con * a.si(beta * (5 * beta - 8))
        elif k == 3:
            assert not a.ev(Ne, x0, b0).contains(0)
        elif k in (6, 12):
            assert step(x0, b0)
        else:
            assert k == 128
    print("ordinary 51, signed p and q", out, qout)
    assert (out, qout) == (1, -9)
    rankone()


if __name__ == "__main__":
    checks([project(k) for k in (0, 1)])
