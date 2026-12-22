"""Exact Jacobian check for the two possible generic simple fixed points."""

import sympy as sp

X = sp.Symbol("X")
S, Q = X**2, X**4
ep = [Q, S, X]
h6 = [X**6, X**5, X**3, Q, S, X]
H = X**8 + 2 * X**6 + X**5 + 3 * X**3 + Q + S + X
L = Q + S + X
a, c, d, q = 1, 1, 1, 1


def check(J):
    if J == S:
        K2, K1 = 2, 1
        R4 = sp.Integer(2)
    else:
        K2, K1 = -1, 2
        R4 = -sp.Rational(3, 2)
    R = R4 * Q + (K2 + R4) * S + K1 * X
    D = H + R
    V = L + J
    p = L + 2 * J
    T = H * (L + a)
    low = [3] + list(range(5, 15)) + [16]
    high = [15] + list(range(17, 31))

    def coeffs(f, rows):
        f = sp.expand(f)
        return sp.Matrix([f.coeff(X, i) for i in rows])

    # The 12-vector residual is nonlinear in M and phi only in E.
    M = T
    eq = (D + c) * V**2 - (M + V) * p
    cols = [D * V, M, D] + [p * x for x in ep]
    mat = sp.Matrix.hstack(*(coeffs(f, low) for f in cols))
    sol = mat.gauss_jordan_solve(coeffs(eq, low))
    assert not sol[1]
    eta, phi, gamma, p4, p2, p1 = sol[0]
    M = T + p4 * Q + p2 * S + p1 * X
    assert coeffs(
        (D + c) * V**2 - eta * D * V - (M + V) * p - phi * M - gamma * D, low
    ).is_zero_matrix

    def highlow(h, l, r, aa, b, cc, dd, qq, v, ee, pp, ff, gg):
        big_d = h + r
        m = h * (L + a) + H * (l + aa) + b
        hi = (
            (big_d + cc) * M**2
            + 2 * (D + c) * M * m
            + dd * D * M
            + d * big_d * M
            + d * D * m
            - 2 * (qq * D * H * V + q * (big_d * H * V + D * h * V + D * H * v))
        )
        lo = (
            (big_d + cc) * V**2
            + 2 * (D + c) * V * v
            - ee * D * V
            - eta * big_d * V
            - eta * D * v
            - (m + v) * p
            - (M + V) * pp
            - ff * M
            - phi * m
            - gg * D
            - gamma * big_d
        )
        return coeffs(hi, high).col_join(coeffs(lo, low))

    result = []
    for i, basis in enumerate(
        [h6, [S, X], ep, [1], ep, [1], [1], [1], ep, [1], ep, [1], [1]]
    ):
        for f in basis:
            ds = [0] * 13
            ds[i] = f
            result.append(highlow(*ds))
    jacobian = sp.Matrix.hstack(*result)
    delta = jacobian.det()
    assert delta == (-9995651316 if J == S else -11368857600)
    print(J, list(sol[0]), delta)


for direction in [S, X]:
    check(direction)
