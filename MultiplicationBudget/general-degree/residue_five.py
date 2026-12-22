"""Combined exact recurrences for RESIDUE-THREE and RESIDUE-FIVE. Keep the weight of the shift."""

from sympy import Matrix, cancel, discriminant, expand, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")
R, *vs = ring(
    "u v w d e H4 H2 H1 j f4 f2 f1 t a i l b p q theta r m n E0 E2 E3 E4 tau delta xx yy zz",
    QQ,
)
(
    u,
    v,
    w,
    d,
    e,
    H4,
    H2,
    H1,
    j,
    f4,
    f2,
    f1,
    t,
    a,
    i,
    l,
    b,
    p,
    q,
    theta,
    r,
    m,
    n,
    E0,
    E2,
    E3,
    E4,
    tau,
    delta,
    xx,
    yy,
    zz,
) = vs
U, V = u - 2 * d, v - 2 * e
h = w - e * u - d * v + 2 * d * e
dt = delta - 2 * theta * tau + 3 * tau * tau
j2, j3 = r * U - m, r * V - n
z1, z2 = m - i, n - l
g = r - a
hY = h * g + V * z1 + U * z2
q0 = z1 * l + z2 * i + 6 * z1 * z2


# y=s^(-1/4), and substitute X/y. All series are monic descending lists.
def add(A, B):
    W = A.copy()
    for k, c in B.items():
        a = W.get(k, R.zero) + c
        if a:
            W[k] = a
        elif k in W:
            del W[k]
    return W


def scale(A, c=1, b=0):
    return {i + b: c * x for i, x in A.items() if i + b <= 13 and c * x}


def mul(A, B):
    Z = {}
    for i, c in A.items():
        for j, d0 in B.items():
            if i + j <= 13:
                Z[i + j] = Z.get(i + j, R.zero) + c * d0
    return {i: c for i, c in Z.items() if c}


def P(A, B):
    Z = {}
    for i, c in A.items():
        for j, d0 in B.items():
            Z[i + j] = add(Z.get(i + j, {}), mul(c, d0))
    return {i: c for i, c in Z.items() if c}


def plus(A, B):
    Z = A.copy()
    for i, c in B.items():
        Z[i] = add(Z.get(i, {}), c)
    return {i: c for i, c in Z.items() if c}


def top(D):
    return {j: {j: R(v0)} for j, v0 in D.items() if v0}


def check(s0, i, c):
    low = {k: v0 for k, v0 in s0.items() if k <= i}
    assert low == ({i: c} if c else {}), (
        i,
        {k: str(x)[:80] for k, x in add(low, {i: -c}).items()},
    )


def coeff(A, B, k):
    z = {}
    for j, c in A.items():
        z = add(z, mul(c, B.get(k - j, {})))
    return z


H = top({0: 1, 2: u, 3: v, 4: H4, 5: w, 6: H2, 7: H1})
L = top({0: 1, 2: d, 3: e})
D = plus(P(H, plus(L, top({4: j}))), top({8: f4, 10: f2, 11: f1, 12: t}))
A = plus(H, top({4: a, 6: d * a + i, 7: e * a + l}))
B = plus(
    {j1: scale(c, tau) for j1, c in H.items()}, top({4: b, 6: d * b + p, 7: e * b + q})
)
E = plus(
    H,
    top(
        {
            4: theta + r,
            6: (theta + r) * d + m + theta * U,
            7: (theta + r) * e + n + theta * V,
            8: E0,
            9: theta * h,
            10: E2,
            11: E3,
            12: E4,
            13: h * delta - j * h * theta - d * E3 - e * E2,
        }
    ),
)
Z = P(P(D, D), P(D, E))
mark = P(
    plus(D, {j1 + 4: c for j1, c in A.items()}),
    plus(D, {j1 + 4: scale(c, 1, 4) for j1, c in B.items()}),
)
beta = {0: R(-1), 4: theta - 2 * tau, 8: dt, 12: (2 * theta - 5 * tau) * dt}
C = {}
J = {}
for k in range(32):
    C[k] = add(
        Z.get(k, {}), scale(add(coeff(C, mark, k), mul(beta, coeff(C, C, k - 4))), -1)
    )
    assert coeff(mark, C, k) == add(
        Z.get(k, {}), scale(mul(beta, coeff(C, C, k - 4)), -1)
    )
    if k <= 19:
        J[k] = add(mark.get(k, {}), scale(coeff(J, C, k), -1))
J[4] = add(J[4], scale(beta, 2))
Sn = plus(H, top({4: r, 6: d * r + m, 7: e * r + n}))
psi = top({0: 1, 2: u - d, 3: v - e})
neg = {k: c for k, c in C.items() if k > 20}
check(C[21], 9, hY)
check(J[5], 13, 0)
check(C[12], 4, g)
check(C[14], 6, u * g + z1)
check(C[15], 7, v * g + z2)
check(C[17], 9, w * g + e * z1 + d * z2 + V * z1 + U * z2)
assert J[6] == {6: j2} and J[7] == {7: j3}
assert J[9] == {9: r * h - (v - e) * j2 - (u - d) * j3}
check(coeff(J, Sn, 13), 13, h * dt)
check(coeff(J, psi, 9), 9, r * h)
check(coeff(J, neg, 25), 13, q0 - r * hY)
print("Laurent recurrence verified through weight 13")
for k, a0, p0, q1, q2 in [
    (2, 6, -2 * z1, 1, 4),
    (3, 7, -2 * z2, 1, 4),
    (4, 4, -2 * g, 2, 5),
    (5, 9, 2 * (e * z1 + d * z2), 1, 4),
]:
    check(coeff(J, Sn, 12 + k), a0, p0)
    check(coeff(J, psi, 8 + k), 8 + k - 4 * q1 - 1, 0)
    check(coeff(J, neg, 24 + k), 24 + k - 4 * q2 - 1, 0)
check(J[8], 4, -2 * g)
for j0, k0, z0, drop in [(6, U, z1, d), (7, V, z2, e)]:
    check(coeff(J, Sn, 12 + j0), j0, -2 * (z0 - drop * g))
    check(J[j0 + 4], j0, -2 * (z0 - (drop + k0) * g))
    check(coeff(J, psi, 8 + j0), j0 - 1, 0)
    check(coeff(J, neg, 24 + j0), j0, 0)
print("All leading terms of rows 17,16,15,14,13 verified")


def reduced():
    _X, k1, k2, m1, m2, h, r, cstar, F0, _a, tau, theta, delta, d, e = symbols(
        "X k1 k2 m1 m2 h r cstar F0 a tau theta delta d e"
    )
    k = Matrix([k1, k2])
    l = Matrix([k2, k1])
    m = Matrix([m1, m2])
    c = -r * l.dot(m) / (h * (1 + r) - r * l.dot(k))
    z = (m - c * k) / (1 + r)
    j = cstar * k - m

    def det(v, w):
        return v[0] * w[1] - v[1] * w[0]

    assert cancel(det(j, z) - (cstar - c) * det(k, m) / (1 + r)) == 0
    assert cancel(l.dot(z) + h * c / r) == 0
    j5 = c * h - (k2 + e) * (c * k[0] - m[0]) - (k1 + d) * (c * k[1] - m[1])
    assert cancel(e * z[0] + d * z[1] - j5 / (1 + r) - h * c / (r * (1 + r))) == 0
    K = symbols("K")
    eq = K * (delta - 2 * theta * tau + 3 * tau**2) - (theta - 3 * tau) * F0
    assert (
        expand(discriminant(eq, tau) - 9 * F0**2 - 4 * K**2 * (theta**2 - 3 * delta))
        == 0
    )
    print("OK: reduced analytic pivots")


reduced()


def residue_scale():
    import sympy as sp

    X, b, c, f, z, v, t = sp.symbols("X b c f z v t")
    d = X**12 + b * X**4 + c * X**2 + X + f
    rem = sp.rem(X**56, d, X)
    J = {i: rem.coeff(X, i) for i in (11, 9, 7, 5, 3)}
    expected = {
        11: -4 * (5 * b**3 * c - 3 * c * f**2 - f),
        9: -2 * (10 * b**3 * f + 15 * b**2 * c**2 - 2 * f**3),
        7: -10 * b * (6 * b * c * f + b + 2 * c**3),
        5: 6 * b**5 - 30 * b**2 * f**2 - 60 * b * c**2 * f - 20 * b * c - 5 * c**4,
        3: 2
        * (5 * b**4 * c - 24 * b * c * f**2 - 8 * b * f - 10 * c**3 * f - 5 * c**2),
    }
    for i, value in J.items():
        assert sp.expand(value - expected[i]) == 0
    T = {}
    for i, k in [(7, 6), (11, -1), (3, 2), (5, 4), (9, -3)]:
        T[i] = sp.expand(J[i].subs({b: z * c**3, f: v / c}) / c**k).subs(c**11, t)
    assert sp.expand(T[7] + 10 * z * (6 * z * v + z + 2)) == 0
    assert sp.expand(T[11] + 4 * (5 * z**3 * t - 3 * v * v - v)) == 0
    sol = {v: -(z + 2) / (6 * z), t: (4 - z * z) / (60 * z**5)}
    assert sp.cancel(T[3].subs(sol) - (7 * z * z - 40 * z + 12) / (6 * z)) == 0
    assert sp.cancel(T[5].subs(sol) + (14 * z * z + 200 * z - 181) / 15) == 0
    assert (
        sp.cancel(T[9].subs(sol) + (z + 2) * (4 * z * z - 23 * z + 46) / (54 * z**3))
        == 0
    )
    print("Monomial remainder and rational elimination verified")


residue_scale()
