"""Exact reconstruction checks for FREE-SEVEN-INVERSE.md, using SymPy.
Each case constructs both products and compares the last product directly.
Also checks the prescribed directions in FIXED-LOW-FLAG.md.
Only the upper rows through 21 are asserted.
"""

import sympy as s

X = s.Symbol("X")


def quotient(F, T):
    return s.div(s.expand(F), T, X)[0].expand()


def check(T, B, C, sigma, v=1, c=12, *, fix=None, rho=None, wgt=1, K=1):
    wgt = s.Rational(wgt)
    K = s.Rational(K)
    assert wgt != 0 and K > 0
    k = 4 * wgt**2 + K / 2
    T, B, C = map(s.expand, (T, B, C))
    tau = T.coeff(X, 13)
    eta = -B.coeff(X, 13) / k
    a = (tau + eta) / 2
    z = (-B.coeff(X, 12) - k * (a * a + 2 * v - T.coeff(X, 12))) / 2
    w = (-B.coeff(X, 11) - 4 * a * z) / (2 * k) - a * v + T.coeff(X, 11) / 2
    if rho is None:
        rho = 1 if eta == 0 else 0
    if fix is not None:
        c = (
            -B.coeff(X, 10)
            - k * (2 * a * w + v**2 - T.coeff(X, 10))
            - 2 * z * (fix + v + rho + a * a)
        ) / (2 * k)
    W = X**7 + a * X**6 + v * X**5 + w * X**4 + c * X**3
    V = W + rho * X**5 + sigma * X**4
    Z0 = z * X**5 + a * z * X**4
    for r in (10, 9, 8):
        Z0 -= s.expand(B + k * (W**2 - T) + 2 * V * Z0).coeff(X, r) * X ** (r - 7) / 2
        if r == 10:
            V += rho * Z0.coeff(X, 3) / z * X**3
    u = Z0.coeff(X, 3) / z
    b = c - u * v
    L = X**5 + u * X**3
    H = X**7 + a * X**6 + b * X**3
    e = (Z0.coeff(X, 1) - z * (u * u + b)) / k
    assert z and ((fix is None and u != 0) or (fix is not None and u == fix))

    def extra(R, U, Z):
        return (
            s.Rational(5, 2) * wgt * R**2
            + (-(U**2) / 2 + s.Rational(5, 8) * U * Z - s.Rational(9, 128) * Z**2) / wgt
            - (s.Rational(5, 2) * wgt - 1 / (2 * wgt)) * T
        )

    Xi = quotient(W * extra(W, V, Z0), T)
    F0 = s.expand(B + k * (W**2 - T) + 2 * V * Z0 + K * Xi)
    qs = -(F0.coeff(X, 6) - a * F0.coeff(X, 7)) / (2 * z)
    gs = (F0.coeff(X, 3) - u * F0.coeff(X, 5) - b * F0.coeff(X, 7)) / 2
    qs += k * rho * e / z
    D = s.Symbol("d")
    EQ = (
        gs
        + k * D * e
        + k * u * sigma * e
        + k * rho * (u**2 + b) * D
        + (qs + k * (sigma - a * rho) * D / z) * (Z0.coeff(X, 2) - k * D - u * a * z)
    )
    roots = s.solve(EQ, D)
    d = roots[0]
    assert d.is_real and s.expand(EQ.diff(D).subs(D, d)) != 0
    q = qs + k * (sigma - a * rho) * d / z
    R = W + d * X**2 + e * X
    Z = s.expand(Z0 - k * (d * X**2 + e * X))
    assert s.expand(X**2 * Z - z * H - z * u * L - Z.coeff(X, 2) * X**4) == 0

    def check_old(F):
        F = s.expand(F)
        for poly, r in [(T, 14), (H, 7), (L, 5), (X**4, 4)]:
            F = s.expand(F - F.coeff(X, r) * poly)
        assert s.degree(F, X) <= 2

    def product(p, v0):
        U = V + p * X**2 + q * X
        check_old(R)
        check_old(U)
        check_old(Z)
        P1 = s.expand((T + wgt * R) ** 2 - (U + 3 * Z / 8) ** 2)
        P2 = s.expand((T + 4 * wgt * R) ** 2 - (2 * U - 3 * Z / 4) ** 2)
        v0 += (p**2 * X**4 * s.Rational(1, 2) - 5 * p * Z * X**2 / 8) / wgt
        check_old(v0)
        J = s.expand(
            (P2 - P1) / (6 * wgt) - (s.Rational(5, 2) * wgt - 1 / (2 * wgt)) * T + v0
        )
        D = s.expand(J - T * R)
        assert s.expand(D - extra(R, U, Z) - v0) == 0
        M = s.expand(T**2 + B + K * R**2 / 2 + K * quotient(R * D, T) - K**2 / 8)
        check_old(M - (4 * P1 - P2) / 3)
        return s.expand((M + s.sqrt(K) * J) * (M - s.sqrt(K) * J))

    def err(p, v0=0):
        return s.expand(quotient(product(p, v0) - (T**2 + B) ** 2, 2 * T) - C)

    base = err(0)
    mat = [err(1) - base] + [err(0, A) - base for A in (R, L, X**4)]
    if eta == 0:
        s1 = mat[0].coeff(X, 13) * wgt / K
        assert (
            s.expand(
                s1 - sigma + a * rho + (B.coeff(X, 11) - 2 * a * B.coeff(X, 12)) / k
            )
            == 0
        )
    M = s.Matrix([[s.expand(col).coeff(X, j) for col in mat] for j in (13, 12, 11, 10)])
    assert M.det() != 0
    p, r, l, f = M.inv() * s.Matrix([-base.coeff(X, j) for j in (13, 12, 11, 10)])
    # Keep quadratic extensions in a rationalized power basis before equality tests.
    p, r, l, f = map(s.radsimp, (p, r, l, f))
    v0 = s.expand(r * R + l * L + f * X**4)
    for j in (9, 8, 7):
        v0 += err(p, v0).coeff(X, j) * X ** (j - 7) / K
    result = s.expand(product(p, v0) - (T**2 + B) ** 2 - 2 * T * C)
    assert s.degree(result, X) <= 20
    if fix is not None:
        center = -tau / 14
        t = 4 * center
        Qc = X**4 + t * X**3
        uc = u - 10 * center**2
        assert (
            s.degree(
                s.expand(L.subs(X, X + center) - 5 * center * Qc - X**5 - uc * X**3), X
            )
            <= 2
        )
        assert s.degree(s.expand(T.subs(X, X + center) - X**14), X) <= 12
        print("centered (t,u)", t, uc, "eta", eta, "v", v)
    print("a =", a, "sigma =", sigma, "B10 =", B.coeff(X, 10), "PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check(X**14, s.Integer(0), s.Integer(0), 1)
    check(X**14, X**10, s.Integer(0), 1)
    check(
        X**14 + X**12 - 2 * X**8 + X**4 + 3,
        X**13 + 3 * X**12 - 5 * X**10 + 4 * X**6 - X,
        X**13 + X**11 - 2 * X**7,
        0,
    )
    check((X - 1) ** 14, s.Integer(0), X**11 - 3 * X**9, -6, v=211, fix=10, rho=1)
    check(X**14 + 2 * X**13 + X**11, X**10, X**12 + 2 * X**8, 0, v=101, fix=-4, rho=1)
    check(
        X**14 - 4 * X**13,
        9 * X**13 - X**11 + X**6,
        X**10 - X**8,
        0,
        v=151,
        fix=0,
        rho=0,
    )
    check(
        X**14 - 3 * X**13 + 2 * X**10,
        4 * X**13 + X**11,
        X**9,
        1,
        v=173,
        fix=3,
        rho=-1,
        wgt=s.Rational(1, 2),
        K=3,
    )
