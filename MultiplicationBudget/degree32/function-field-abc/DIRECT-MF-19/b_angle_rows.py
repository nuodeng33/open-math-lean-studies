"""B-EIGHT ordinary wall calculation, including subleading antisymmetric row."""

import b_angles as angles
import sympy as sp

p, q, k, l, h, x, y, r, j, V, z, b, T = sp.symbols("p q k l h x y r j V z b T")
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
alpha = -2 * V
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

Y28, Y26, Y25, Y23 = sp.symbols("Y28 Y26 Y25 Y23")
delA = sp.symbols("delA")
P0 = {
    (0, 0): 1,
    (0, 2): a,
    (0, 3): b1,
    (0, 5): g,
    (1, 0): 1,
    (1, 2): A + p * x,
    (1, 3): B + q * x,
    (1, 4): k * (p * x + A - k),
    (1, 5): h * V + k * (q * x + B - l) + l * (p * x + A - k),
    (1, 6): l * (q * x + B - l),
    (2, 0): z,
    (2, 2): p * r + k * z,
    (2, 3): q * r + l * z,
    (3, 0): b,
}
Y0 = {(0, i): v for i, v in Y.items()}
Y0.update({(0, 4): Y28, (0, 6): Y26, (0, 7): Y25})


def mu(A, B, a, b):
    return sp.expand(
        sum(v * B[a - i, b - k] for (i, k), v in A.items() if (a - i, b - k) in B)
    )


def di(Y, n=5):
    out = {}
    for i in range(n + 1):
        for j in range(8):
            out[i, j] = sp.expand(Y.get((i, j), 0) - mu(P0, out, i, j))
    return out


Q0 = di(Y0)
D0 = {(i, j): v for (i, j), v in di(Q0, 1).items() if 4 * i + j <= 7}
N0 = {(0, 0): 1, (0, 2): A - k, (0, 3): B - l}
for (i, ind), v in N0.items():
    D0[1, ind] -= alpha * v
    D0[0, ind + 4] -= delA * v
Gx = p * (Q0[5, 7] + k * Q0[5, 5] + l * Q0[5, 4]) - q * (
    Q0[5, 6] + k * Q0[5, 4] + l * Q0[5, 3]
)
Gr = p * Q0[4, 7] - q * Q0[4, 6]


def G(i, j):
    return sp.expand(
        Q0[i, j]
        - mu(P0, D0, i, j)
        - alpha * mu(D0, D0, i - 1, j)
        - delA * mu(D0, D0, i, j - 4)
    )


G12 = {(2, 0): G(2, 0), (1, 4): G(1, 4)}


def G1(i, j):
    return sp.expand(G(i, j) - mu(G12, P0, i, j))


G10 = {(2, 2): G1(2, 2), (1, 6): G1(1, 6), (2, 3): G1(2, 3), (1, 7): G1(1, 7)}


def G2(i, j):
    return sp.expand(G1(i, j) - mu(G10, D0, i, j))


L0 = {(0, i): v for i, v in L.items()}


def C1(i, j):
    return sp.expand(mu(D0, L0, i, j) - P0.get((i, j), 0))


assert sp.expand(G2(3, 2) - A * G2(3, 0) - V6) == 0
assert sp.expand(G2(3, 3) - B * G2(3, 0) - V5.subs({y: x, sp.Symbol("j"): r})) == 0
A6, A5 = [sp.expand(G2(2, n) - m * G2(2, 4)) for n, m in [(6, A), (7, B)]]
C6, C5 = [sp.expand(C1(0, n) - m * C1(0, 4)) for n, m in [(6, A), (7, B)]]
AG = sp.expand(q * A6 - p * A5)
CG = sp.expand(q * C6 - p * C5)

M = sp.Matrix(
    [
        [
            2 * (-3 * b * z + 6 * b + 6 * z**2 - 10 * z + 3),
            -6 * b - 3 * z**2 + 12 * z - 5,
        ],
        [-6 * b - 3 * z**2 + 12 * z - 5, 2 * (b - 3 * z + 2)],
    ]
)
F0 = -8 * V**3 + 20 * V**2 - 18 * V + 5
F = sp.cancel(V6 / p)
zz, bb, xx, rr, vv = sp.symbols("zz bb xx rr vv")
H1, H2 = [
    sp.cancel(w / M.det())
    for w in (sp.Matrix([[F0 + 2 * V * r, -2 * V * x]]) * M.adjugate())
]


def coefs(ex):
    return sp.Poly(ex, p, q, k, l, h, Y25, Y26, Y28).as_dict()


gx, gr, cg, ag = map(coefs, (Gx, Gr, CG, AG))
keys = sorted(set(gx) | set(gr) | set(cg) | set(ag))


def coe(expr):
    return next(iter(coefs(expr)))


I = (
    q * Y26
    - p * Y25
    + 7 * Y28 * (l * p - k * q)
    + 140 * k**3 * q
    - 28 * (k**2 * l * p + l**2 * q)
    + 147 * k**2 * p * q
    - 21 * (k * l * p**2 + l * q**2)
    + 15 * h * k * p
    + 30 * k * p**2 * q
)
J = q**3 + l * p**3 - 3 * k * p**2 * q
XX, YY, HH = sp.symbols("XX YY HH")
sub = {
    k: XX / 4 - 3 * p / 8,
    l: YY / 4 - 3 * q / 8,
    h: sp.Rational(5, 8) * p * q - HH / 2,
}
Z6 = Y26 - 7 * XX * Y28 / 4 + 35 * XX**3 / 16 - 7 * YY**2 / 4
Z7 = Y25 - 7 * YY * Y28 / 4 + 7 * XX**2 * YY / 16 + 15 * HH * XX / 8
K = q**3 + YY * p**3 / 4 - 3 * XX * p**2 * q / 4
assert (
    sp.expand(
        I.subs(sub)
        - (q * Z6 - p * Z7 + 63 * K / 16 - 189 * p**3 * q / 64 + 45 * HH * p**2 / 16)
    )
    == 0
)
assert sp.expand(J.subs(sub) - K - 3 * p**3 * q / 4) == 0
assert sp.expand(V6 - p * F) == 0
M0 = -4 * V**2 - 6 * V + 6 * z + 6
assert sp.expand(F - F0 - x * M0 - 2 * V * r) == 0
g = sp.Matrix([4 * b + z**3 - 5 * z + 2, -3 * b + 4 * z - 2])
R0 = 2 * b - 2 * z + sp.Rational(6, 7)
H = (3 * z - 2) * b + z**3 - 4 * z**2 + 3 * z - sp.Rational(4, 7)
X = sp.Matrix([x, r])
R = R0 + 2 * g.dot(X) + X.dot(M * X)
grad = sp.Matrix([(h * H + p * q * R).diff(i) for i in (z, b)])


def f4(m):
    return sp.Matrix([f.get(coe(m), 0) for f in (cg, ag, gx, gr)])


T = sp.Matrix([CG, AG, Gx, Gr])
res = (
    T
    - I * f4(q * Y26)
    - J * f4(q**3)
    - p**3 * q * f4(p**3 * q)
    - h * p**2 * f4(h * p**2)
)
W1 = sp.Matrix([-3, M0, -M[0, 0], -M[1, 0]])
W2 = sp.Matrix([0, -2 * V**2, -V * M[0, 1], -V * M[1, 1]])
assert all(
    sp.expand(v) == 0
    for v in (res + res[0] * W1 / 3 - k * p * (h * W2 - 2 * sp.Matrix([0, 0, *grad])))
)
S = sp.symbols("S")
E = sp.cancel((V3 - l * V6 - k * V5).subs({y: x, j: r, h: p * q / S}) * S / (p * q))
L3 = sp.expand(x * E - (V - 1) * F)
from math import prod as sp_prod


def vec(z0, b0, x0, r0, V0, s0):
    def fp0(expr):
        var = (z, b, x, r, V, S)
        return sum(
            int(c) * sp_prod(a ** int(n) for a, n in zip((z0, b0, x0, r0, V0, s0), m))
            for m, c in sp.Poly(expr, *var, domain="ZZ").terms()
        )

    def fv(expr):
        n, d = sp.sympify(expr).as_numer_denom()
        return fp0(n) / fp0(d)

    def lim(m):
        c, a, u, v = f4(m)
        return fv(H1) * fv(u) + fv(H2) * fv(v) - x0 * fv(a) - fv(F) * fv(c) / 3

    a0 = lim(q * Y26)
    b1 = lim(q**3)
    c0 = lim(p**3 * q) + lim(h * p**2) / s0 + 3 * b1 / 4 + 9 * (1 - 10 / s0) * a0 / 16
    return a0, b1 + 63 * a0 / 16, c0, fv(L3)


assert (
    sp.expand(U6 + 3 * p * x)
    == sp.expand(U5 + 3 * q * y)
    == sp.expand(U3 - l * U6 - k * U5 + 3 * h * (V - 1))
    == 0
)
assert sp.expand(V5 - q * F.subs({x: y, r: j})) == 0
assert sp.expand(U2[13] - h * (6 * V - 3 - 2 * V**2) - 6 * p * q * x * y) == 0
assert (
    sp.expand(
        S * (V3 - l * V6 - k * V5).subs(h, p * q / S) / (p * q)
        - (
            -16 * V**3
            + 34 * V**2
            + (6 * z - 24) * V
            - 6 * z
            + 5
            + S
            * (
                -16 * V**3
                + 20 * V**2 * (x + y + 2)
                + 2 * V * (j + r)
                - 24 * V * x * y
                - 36 * V * (x + y + 1)
                + 18 * x * y
                + 15 * (x + y)
                + 10
            )
        )
    )
    == 0
)


def ordinary():
    a = angles
    opts = []
    for i in (0, 1):
        f0 = a.op(a.W.resultant(a.Qg, 1 - i), i)
        f1 = a.op(a.W.resultant(a.Qf, 1 - i), i)
        opts.append(
            a.re(next(m for m, n in f0.gcd(f1).factor()[1] if m.degree() == 89))
        )
    out = []
    for z0 in opts[0]:
        for t0 in opts[1]:
            if any(not a.ev(v, z0, t0).contains(0) for v in (a.W, a.Qf, a.Qg)):
                continue
            cv = -a.ev(a.A, z0, t0) / a.ev(a.B, z0, t0)

            def fv(v, z0=z0, t0=t0, cv=cv):
                return a.ev(v, z0, t0, cv)

            d0, l0 = fv(a.dd), fv(a.dl)
            vv = -fv(a.Z) / (6 * l0 * d0)
            xv = fv(a.rr) / d0
            rv = fv(a.fp(a.r1)) / d0
            aa, bb, cc, h3 = vec(z0, t0, xv, rv, vv, cv)
            jac = fv(a.Fz) * fv(a.Gb) - fv(a.Fb) * fv(a.Gz)
            kap = -a.si(l0) * a.si(jac)
            db = (
                fv(a.Gz) * fv(a.F.derivative(2)) - fv(a.Fz) * fv(a.G.derivative(2))
            ) / jac
            dz = (
                fv(a.Fb) * fv(a.G.derivative(2)) - fv(a.Gb) * fv(a.F.derivative(2))
            ) / jac

            def dot(v, db=db, dz=dz, fv=fv):
                return (
                    fv(v.derivative(0)) * dz
                    + fv(v.derivative(1)) * db
                    + fv(v.derivative(2))
                )

            dv = vv * (dot(a.Z) / fv(a.Z) - dot(a.dl) / l0 - dot(a.dd) / d0)
            dx = (dot(a.rr) - xv * dot(a.dd)) / d0
            dq = 6 * xv**2 + 12 * cv * xv * dx + (6 - 4 * vv) * dv
            delta = kap * a.si(dq)
            out.append((cv, xv, vv, aa, bb, cc, h3, delta))
    out.sort()
    assert len(out) == 11
    assert [row[-1] for row in out] == [-1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1]
    values = {1: 0, -1: 0}
    for cv, xv, vv, aa, bb, cc, h3, delta in out:
        print(*(a.rang(t) for t in (cv, xv, vv, aa, bb, cc, h3)), delta)
        for t in (cv, xv, vv, aa, bb, cc, h3):
            a.si(t)
        values[-a.si(cv * (5 * cv - 8))] += delta * a.si((5 * cv - 8) * xv * h3 * bb)
    assert values == {1: 1, -1: -2}


def special():
    a = angles
    (zr,) = a.re(a.op(a.fp(a.a3)))

    def val(P, cv=0):
        n, _ = sp.Poly(P, a.z, a.c).clear_denoms()
        return a.ev(a.sinc(P), zr, 0, cv) / int(n)

    cv = a.sroots()[0]
    vv = -7 * val(a.sV, cv) / (6 * val(a.sL))
    coeff = -8 * vv**3 + 20 * vv**2 - 18 * vv + 5 + 2 * vv * 3 * zr / 8
    assert a.si(coeff) == -1 and a.si(val(a.sDisc, cv)) == 1
    print("singular", a.rang(cv), a.rang(coeff))


if __name__ == "__main__":
    angles.full()
    ordinary()
    special()
