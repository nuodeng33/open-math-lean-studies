"""Jacobian checks for GEOMETRIC-TAIL-44, using exact arithmetic."""

import sympy as s

X, t = s.symbols("X t")


def data(r):
    (
        d,
        e,
        u,
        v,
        h4,
        h3,
        h2,
        h1,
        MH,
        ML,
        M2,
        M1,
        q,
        f,
        m,
        n,
        r0,
        g,
        j,
        s0,
        vT,
        vH,
        vL,
        v2,
        v1,
        wT,
        wH,
        lam,
        ab,
    ) = r
    U = u - 2 * d
    J = v - 2 * e
    h = h3 - u * e - v * d + 2 * d * e
    L = X**4 + d * X**2 + e * X
    H = X**8 + u * X**6 + v * X**5 + h4 * X**4 + h3 * X**3 + h2 * X**2 + h1 * X
    T = H * L
    M = T + MH * H + ML * L + M2 * X**2 + M1 * X
    S = H + r0 * L + g * X**2 + j * X + s0
    D = q * S + f * L + m * X**2 + n * X
    P = M**2 - D**2
    Z = S * (P + vT * T + vH * H + vL * L + v2 * X**2 + v1 * X) + wT * T + wH * H

    def coords(q, f, m, n):
        return [
            q * q,
            q * m,
            q * n,
            2 * f * m - U * f * f,
            2 * f * n - J * f * f,
            2 * m * n - h * f * f,
        ]

    b = q / 2
    Rs = coords(1, r0, g, j)
    Ds = coords(q, q * r0 + f, q * g + m, q * j + n)
    Ks = [
        0,
        0,
        0,
        q * m + 5 * b**3 * U,
        q * n + 5 * b**3 * J,
        q * (U * n + J * m) + 5 * b**3 * (h + 2 * U * J),
    ]
    p, w, y, c, d, e = [
        x + lam * (b * z + a) + lam**2 * z / 4 for x, z, a in zip(Ds, Rs, Ks)
    ]
    return (
        Z,
        [
            2 * ab * w - U * ab**2 - p * c,
            2 * ab * y - J * ab**2 - p * d,
            2 * w * y - h * ab**2 - p * e,
        ],
        S,
        P,
        [T, H, L, X**2, X, s.S.One],
        b,
    )


r = s.Matrix(
    [
        0,
        0,
        0,
        0,
        0,
        1,
        0,
        0,
        0,
        0,
        0,
        0,
        2,
        -6,
        1,
        3,
        1,
        1,
        0,
        0,
        0,
        0,
        0,
        -s.Rational(329, 3),
        -s.Rational(290, 3),
        0,
        0,
        -2,
        -9,
    ]
)
z0, marks, ss0, pp0, V0, b0 = data(r)
assert marks == [0, 0, 0]


def column(r, i):
    z, ms, ss, _, _, _ = data(r + t * s.eye(len(r))[:, i])
    dz = s.Poly(s.diff(z, t).subs(t, 0), X)
    ds = s.diff(ss, t).subs(t, 0)
    sy = s.Poly(s.div(z0 * ds, 3 * ss0, X)[0], X)
    bottom = [s.diff(p, t).subs(t, 0) for p in ms]
    return s.Matrix([dz.nth(i) for i in range(30, 4, -1)] + bottom), s.Matrix(
        [dz.nth(i) - sy.nth(i) for i in range(30, 4, -1)] + bottom
    )


cols = list(zip(*(column(r, i) for i in range(len(r)))))
F = s.Matrix.hstack(*cols[0])
G = s.Matrix.hstack(*cols[1])
assert F.shape == (29, 29)
determinant = F.det(method="domain-ge")
assert determinant == 22197203278823424
print("Mark residuals all zero. Exact 29 by 29 determinant", determinant)
assert G.det(method="domain-ge") == s.Rational(5545665034119544832, 2187)
print("Geometric Y matrix before final triangular factor", G.det(method="domain-ge"))


# Different cut. Match only the degree-32 block through 6, and
# use the predicted actual degree-44 coefficient at 17.
direction = G.inv(method="DM")[:, 25]
dv = data(r + t * direction)


def variation(a):
    return s.diff(a, t).subs(t, 0)


dpp = variation(dv[3])
dV = [variation(z) for z in dv[4]]
db = variation(dv[5])

N = 28


def head(a, d):
    a = s.Poly(a, X)
    return [a.nth(d - i) if i <= d else s.S.Zero for i in range(N)]


def mul(a, b):
    return [sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(N)]


def div(a, b):
    assert b[0] == 1
    out = []
    for i in range(N):
        out.append(a[i] - sum(out[j] * b[i - j] for j in range(i)))
    return out


def shift(a):
    return [s.S.Zero] * 4 + a[: N - 4]


def mat(a, V):
    return s.Matrix([mul(a, head(poly, 12))[9:16] for poly in V]).T


z = head(z0, 32)
square = div(mul(mul(z, z), z), head(ss0, 8))
Y = [s.S.One]
for i in range(1, N):
    Y.append((square[i] - sum(Y[j] * Y[i - j] for j in range(1, i))) / 2)
dY = [s.S.Zero] * (N - 1) + [s.Rational(3, 2)]
dz, ds = head(variation(dv[0]), 32), head(variation(dv[2]), 8)
assert [2 * y for y in dY] == [
    i - j
    for i, j in zip(mul(Y, div([3 * a for a in dz], z)), mul(Y, div(ds, head(ss0, 8))))
]
P = head(pp0, 24)
dP = head(dpp, 24)
C = []
for i in range(N):
    C.append(
        Y[i]
        - sum(C[j] * P[i - j] for j in range(i))
        - b0 * sum(C[j] * C[i - 4 - j] for j in range(i - 3))
    )
den = [a + 2 * b0 * b for a, b in zip(P, shift(C))]
dC = div([a - b - db * c for a, b, c in zip(dY, mul(C, dP), shift(mul(C, C)))], den)
dDen = [a + 2 * db * b + 2 * b0 * c for a, b, c in zip(dP, shift(C), shift(dC))]
R = div(C, den)
dR = div([a - b for a, b in zip(dC, mul(R, dDen))], den)
M = mat(R, V0)
dM = mat(dR, V0) + mat(R, dV)
x = M[:6, :].inv() * s.Matrix(C[21:27])
dx = M[:6, :].inv() * (s.Matrix(dC[21:27]) - dM[:6, :] * x)
defect = dC[27] - (dM[6, :] * x + M[6, :] * dx)[0]
print("Directional derivative of the actual output 17", dY[27] - defect)


assert dY[27] - defect == s.Rational(-182245005891, 661094788804)
