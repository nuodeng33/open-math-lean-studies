"""Original Laurent recursions for the two collective orders of the seven defects."""

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")
R, *vs = ring(
    "u v w d e H4 H2 H1 j f4 f2 f1 t a i l b p q theta r m n E0 E2 E3 E4 tau delta amp y2 ly lz lx",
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
    amp,
    y2,
    ly,
    lz,
    lx,
) = vs
U, V = u - 2 * d, v - 2 * e
h = w - e * u - d * v + 2 * d * e


def records(special):
    if special:
        i, l = amp * U, -amp * V
        m, n = 2 * i, 2 * l
        r, a, theta = R.zero, R.zero, 3 * tau
        x3 = R(QQ(2, 3))
        Y0, Ypow, Z0 = y2, 8, -x3
    else:
        a, i, l = vs[13:16]
        theta, r, m, n = vs[19:23]
        x3 = lx
        Y0, Ypow, Z0 = ly, 4, lz
    dt = delta - 2 * theta * tau + 3 * tau * tau
    j2, j3 = r * U - m, r * V - n
    z1, z2 = m - i, n - l
    g = r - a
    hY = h * g + V * z1 + U * z2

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
        {j1: scale(c, tau) for j1, c in H.items()},
        top({4: b, 6: d * b + p, 7: e * b + q}),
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
            Z.get(k, {}),
            scale(add(coeff(C, mark, k), mul(beta, coeff(C, C, k - 4))), -1),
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

    # negative part replaces C-minus directly
    dn = plus(
        plus(
            {k + 12: scale(v, x3) for k, v in Sn.items()},
            {k + 16: scale(v, Y0, Ypow) for k, v in psi.items()},
        ),
        {20: {0: Z0}},
    )
    M = P(J, plus(dn, neg))
    G = plus(
        {k: v for k, v in C.items() if k <= 20},
        {k: scale(v, -1) for k, v in dn.items()},
    )
    F = plus(
        plus(
            plus(mark, {k + 4: mul(v, beta) for k, v in G.items()}),
            {k: v for k, v in M.items() if k <= 24},
        ),
        {24: {0: x3**2}},
    )
    Y = P(F, G)
    T = P(H, L)
    p12 = Y[32]
    Y = plus(Y, {k + 32: scale(mul(p12, v), -1) for k, v in T.items()})
    p8 = Y[36]
    Y = plus(Y, {k + 36: scale(mul(p8, v), -1) for k, v in H.items()})

    return Y, C, M, z1, z2, j2, j3, hY


Y, C, M, z1, z2, j2, j3, hY = records(False)
b6 = (lx * lx + 2 * lz) * z1 + lx * lz * j2
b5 = (lx * lx + 2 * lz) * z2 + lx * lz * j3
b3 = (
    (lx * lx + 2 * lz) * (V * z1 + U * z2)
    + lx * lz * h * r
    + 2 * lz * (ly * h - hY)
    + e * b6
    + d * b5
)
for n0 in (11, 10, 9, 7, 6, 5, 3):
    assert not any(w0 < 12 - n0 for w0 in Y[44 - n0])
    assert Y[44 - n0].get(12 - n0, R.zero) == {6: b6, 5: b5, 3: b3}.get(n0, R.zero)
print("order 8 correct")

for k in (11, 10, 9, 7):
    A = Y[44 - k].get(16 - k, R.zero)
    B = (3 * lx**2 + 2 * lz) * {10: z1, 9: z2, 7: v * z1 + u * z2}.get(k, R.zero)
    assert A == B, k
print("four higher entries at order 7 verified for general trial data")
Y, C, M, z1, z2, j2, j3, hY = records(True)
mb = {k: M[24 + k].get(8 + k, R.zero) for k in (2, 3, 5)}
Gamma = {6: mb[2], 5: mb[3], 3: mb[5] + v * mb[2] + u * mb[3]}
X = R(QQ(2, 3))
target = {
    6: 4 * tau * z1 / 3,
    5: 4 * tau * z2 / 3,
    3: 4 * tau * (e * z1 + d * z2) / 3 - 32 * z1 * z2 / 3,
}
for k in (11, 10, 9, 7, 6, 5, 3):
    A = Y[44 - k].get(16 - k, R.zero) - X * Gamma.get(k, 0)
    if k == 3:
        A -= 2 * X * (C[21].get(13, R.zero) - y2 * h)
    assert A == target.get(k, R.zero), k
assert Y[33].get(9, R.zero) == 0
assert Y[37][13] - v * Y[34][10] - u * Y[35][11] == -14 * z1 * z2 / 3
print("two transverse coefficients and the collective order 7 verified")
