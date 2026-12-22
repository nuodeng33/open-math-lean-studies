"""Exact test of RESIDUE-CROSSING (4)-(11) with every basis pair."""

from sympy import QQ, Matrix, cancel, expand, symbols
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")


def joint():
    R, *params = ring("u v w d e j q0 q1 q2 q3 q4 q5 q6", QQ)
    u, v, w, d, e, j, q0, q1, q2, q3, q4, q5, q6 = params

    def ser(*x):
        return list(x) + [R.zero] * (14 - len(x))

    def plus(*f):
        return [sum(col, R.zero) for col in zip(*f, strict=True)]

    def times(f, g):
        return [sum((f[i] * g[l - i] for i in range(l + 1)), R.zero) for l in range(14)]

    def move(f, r):
        return ([R.zero] * r + f)[:14]

    def divide(f, g):
        assert g[0] == 1
        y = []
        for i in range(14):
            y.append(f[i] - sum((g[t] * y[i - t] for t in range(1, i + 1)), R.zero))
        return y

    one, zero = R.one, R.zero
    H = ser(one, zero, u, v, zero, w)
    L = ser(one, zero, d, e, j)
    D = plus(times(H, L), move(ser(q6, q5, q4, q3, q2, q1, q0), 6))
    h = w - u * e - v * d + 2 * d * e
    mu = q3 - e * q6 - d * q5
    # E, HE, H^2, Pi_6 in the correct assigned degrees.
    V8 = [H] + [move(ser(one), 8 - i) for i in (4, 2, 1, 0)]
    V16 = [times(H, f) for f in V8] + [move(ser(one), 16 - i) for i in range(7)]
    for f in V16:
        x = divide(f, D)
        assert x[5] == f[0] * h and times(L, x)[9] == -f[0] * mu
    # Bilinear expansion of (D^2+DU+M)(DS+B), tested on all basis pairs.
    F = [times(D, D)] + [move(times(D, f), 4) for f in V8] + [move(f, 8) for f in V16]
    G = [times(D, f) for f in V8] + [move(f, 4) for f in V16]
    for i, f in enumerate(F):
        for l, g in enumerate(G):
            Z = times(f, g)
            A = divide(divide(divide(Z, D), D), D)
            scalar1 = int(i == 0 and l == 5) + int(i == 1 and l == 0)
            scalar2 = int(i == 1 and l == 5) + int(i == 6 and l == 0)
            assert A[9] == h * scalar1
            assert times(L, A)[13] == -mu * scalar1 + h * scalar2
    print("all", len(F) * len(G), "basis products in (4)-(5) verified")
    for k in (3, 4):
        f = QQ(k, k + 1)
        leading = -QQ(k * (k + 1) * (k + 2), 6) * (f**3 - 1) - QQ(
            k * k * (k + 1), 2
        ) * (f - f**2)
        assert leading == QQ(k * (2 * k + 1) * (3 * k + 2), 6 * (k + 1) ** 2)
    print("both leading coefficients in (8) verified")


def mark():
    s, L, t, q, A, r, c, h = symbols("s lambda theta q a r c h")
    z = s + L / s
    b = t - q - z
    assert cancel(z + b + q - t) == 0
    assert (
        cancel((z + b) * q + L + b * q - c + (2 * q * q + (z - 2 * t) * q + c - L)) == 0
    )
    x1, x2, y1, y2, k1, k2 = symbols("x1 x2 y1 y2 k1 k2")
    Q = Matrix([y1, y2])
    W = Matrix([x1, x2])
    K = Matrix([k1, k2])
    i = Q + A * (K - W / r)
    g = i[0] * x2 + i[1] * x1 - h * A * r
    assert expand(g.diff(A) - (k1 * x2 + k2 * x1 - 2 * x1 * x2 / r - h * r)) == 0
    print("regular scaling and degree-20 mark equations verified")


joint()
mark()
