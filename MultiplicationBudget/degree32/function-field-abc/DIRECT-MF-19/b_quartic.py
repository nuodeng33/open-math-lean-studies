"""A regular B branch in the quartic flag. Exact univariate and Bernstein checks."""

from functools import cache
from math import comb

import sympy as sp
from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Enable assertions.")

t, A, B, C, d, e, r = sp.symbols("t A B C d e r")
x, y, z, h = sp.symbols("x y z h")
scale = 1 << 16


def pure():
    D = t**2 + d * t + e
    P = t**3 + A * t**2 + B * t + C
    Q = sp.div(t**8, P, t)[0]
    beta = -sp.expand(P * Q).coeff(t, 2)
    W = sp.div(Q, D, t)[0]
    V = sp.expand(Q - D * W)
    M, N = (P + W) / 2, (P - W) / 2
    q = A + d / 2
    assert sp.degree(V, t) <= 1
    assert sp.expand(N).coeff(t, 2) == q
    assert sp.degree(sp.expand(t**8 - P * Q - beta * D), t) <= 1
    U = sp.expand(P * (W + (t + r - 2 * q) * D) + (t + r) * Q + beta)
    assert (
        sp.expand(
            M**2
            - N**2
            + beta
            - 2 * q * D * N
            + q * V
            + (t + r - q) * (2 * D * M + V)
            - U
        )
        == 0
    )

    T = P * W + beta + q * (Q - D * P)
    cols = [T, t * T, Q + D * P, t * (Q + D * P), t**2 * (Q + D * P), Q - D * P, P]
    lin = sp.Matrix([[sp.expand(f).coeff(t, i) for f in cols] for i in range(1, 8)])
    return U, sp.expand(lin.det(method="domain-ge"))


def regular():
    U, transverse = pure()
    sub = {A: 1, B: -x, C: y, r: z + 1}
    U = sp.expand(U.subs(sub))
    assert sp.expand(U.coeff(t, 2).diff(e) - (d + z)) == 0
    ee = (d**3 + d**2 + d + (d + 2) * (x * (z + 1) + y) + z + 1) / (d + z)
    U = sp.Poly(sp.cancel(U.subs(e, ee)), t)
    m = d * (z - 1) - 1
    p = 2 * z - d
    w = (d + 2) * ((z + 1) * (x + 1) + y) - d - 1
    f = (d + 2) * (z - x) * y - ((d + 1) * z + 2) * x**2 + (2 * z - 1) * x + z
    g = (
        (d + 2) * y**2
        + (d * z * x + 4 * x - 2 * z + 1) * y
        - z * (3 * x**2 + 4 * x + 1)
        + x**3
        + 3 * x**2
        + x
    )
    assert all(
        sp.expand(U.nth(i) - u) == 0 for i, u in enumerate([g, f, 0, w, m, p, 3])
    )

    yy = -f.subs(y, 0) / ((d + 2) * (z - x))
    G = sp.cancel((d + 2) * (z - x) ** 2 * g.subs(y, yy))
    W = sp.cancel(w.subs(y, yy))
    # Increasing powers of t after x = z*t/(1+t).
    coeffs = [
        -d * z**3,
        -(z**3) * (5 * d * z + 2 * d + 4 * z),
        -(z**3) * (7 * d * z**2 + 8 * d * z + d + 8 * z**2 + 7 * z),
        z**4 * (d + 1) * (d * z**2 - 8 * z - 4),
        z**4 * (d + 1) * (2 * d * z**2 + z**2 - 2 * z - 1),
        z**6 * (d + 1) ** 2,
    ]
    assert (
        sp.cancel(
            (1 + t) ** 5 * G.subs(x, z * t / (1 + t))
            - sum(c * t**i for i, c in enumerate(coeffs))
        )
        == 0
    )
    edge = G.subs(x, 3).subs(d, d + 2 * z / 7).subs(z, z + 3)
    assert all(v > 0 for v in sp.Poly(edge, d, z).coeffs())
    assert edge.subs({d: 0, z: 0}) > 0

    tr = transverse.subs(sub).subs(e, ee).subs(y, yy)
    J = sp.cancel((d + 2) ** 2 * (d + z) * (z - x) ** 3 * tr / 16)
    rows = [
        [a.diff(i) for i in (d, z, x)] + [n * a]
        for a, n in ((G, 0), (m, 2), (p, 1), (W, 3))
    ]
    K = sp.cancel((z - x) ** 2 * sp.Matrix(rows).det(method="domain-ge"))
    print("Pure rows, both Jacobians and unique branch checked.", flush=True)
    return G, J, K, m, W


def trim(f):
    # h=1/d, new z=old z/d.
    poly = sp.Poly(f, d, z, x, domain=sp.ZZ)
    k = max(i + j for i, j, _ in poly.monoms())
    return sum(c * h ** (k - i - j) * z**j * x**r0 for (i, j, r0), c in poly.terms())


@cache
def basis(n, a, b):
    return fmpz_mat(
        [
            [
                sum(
                    comb(i, j) * a ** (i - j) * b**j * comb(n - i, k - j)
                    for j in range(max(0, k + i - n), min(k, i) + 1)
                )
                for i in range(n + 1)
            ]
            for k in range(n + 1)
        ]
    )


def coeff(f):
    poly = sp.Poly(f, h, z, x, domain=sp.ZZ)
    n, m, l = poly.degree_list()
    mat = fmpz_mat((n + 1) * (m + 1), l + 1)
    for (a, b, c), v in poly.terms():
        mat[a * (m + 1) + b, c] = int(v) * scale ** (n + m + l - a - b - c)
    return n, m, l, mat


def check(sign, form, box, corner=False):
    """Tensor-product Bernstein coefficients with row index z and columns (h,x)."""
    n, m, l, mat = form
    a, b, c, d0, e0, f = box
    bx = basis(l, e0, f)
    bh = basis(n, a, b)
    bz = basis(m, c, d0)
    tmp = mat * bx.transpose()
    tmp = bh * fmpz_mat(n + 1, (m + 1) * (l + 1), tmp.entries())
    data = [
        tmp[i, k * (l + 1) + j]
        for i in range(n + 1)
        for j in range(l + 1)
        for k in range(m + 1)
    ]
    vals = bz * fmpz_mat((n + 1) * (l + 1), m + 1, data).transpose()
    if corner:
        assert a == e0 == 0 and sign == 1
        return all(t0 >= 0 for t0 in vals.entries()) and all(
            vals[i, vals.ncols() - 1] > 0 for i in range(m + 1)
        )
    if sign > 0:
        return all(t0 > 0 for t0 in vals.entries())
    return all(t0 < 0 for t0 in vals.entries())


def validate():
    G, J, K, m, W = regular()
    num, den = sp.fraction(W)
    amp = trim(9 * m**3 * den**2 - num**2)
    cond = [
        coeff(i)
        for i in [
            z - h - h * h,
            10 * (z - h - h * h) - (2 * z - 1) ** 2,
            z - h * x,
            amp,
        ]
    ]
    G0 = trim(G)
    K0 = trim(K)
    gf, jf, kf = coeff(G0), coeff(trim(J)), coeff(K0)
    adjusted = coeff(K0 - 10 * (2 * z + 1) * z**3 * G0)

    def visit(box):
        a, b, c, d0, e0, f = box
        if any(check(-1, u, box) for u in cond):
            return 1
        if check(1, gf, box) or check(-1, gf, box):
            return 1
        if check(1, jf, box) and (
            check(1, kf, box) or check(1, adjusted, box, corner=(a == e0 == 0))
        ):
            return 1
        assert min(b - a, d0 - c, f - e0) > 1, box
        i, j, k = (a + b) // 2, (c + d0) // 2, (e0 + f) // 2
        return sum(
            visit((aa, bb, cc, dd, ee, ff))
            for aa, bb in [(a, i), (i, b)]
            for cc, dd in [(c, j), (j, d0)]
            for ee, ff in [(e0, k), (k, f)]
        )

    leaves = visit((0, 3 * scale // 2, scale // 16, 7 * scale // 2, 0, 3 * scale))
    print("Regularity over the full sector checked, leaves =", leaves)


if __name__ == "__main__":
    validate()
