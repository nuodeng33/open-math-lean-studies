"""Exact identities for the two odd coordinates of D and the cubic response."""

import sympy as S

if not __debug__:
    raise RuntimeError("Enable assertions")

X, x, y, m = S.symbols("X x y m")
A, d, r, c, q = S.symbols("A d r c q")
eta = (A, d, r, c, q)
J = (16, 13, 11, 9, 7, 5)
W = (14, 12, 10, 8, 6, 3)
V = S.symbols("V0:33")


def mul(U, V, L):
    return [
        S.expand(
            sum(
                U[j] * V[i - j]
                for j in range(max(0, i + 1 - len(V)), min(i + 1, len(U)))
            )
        )
        for i in range(L)
    ]


def power(P, p, L):
    coeff = [S.S.One]
    for j in range(1, L):
        coeff.append(
            S.expand(
                sum(
                    ((1 + p) * i - j) * P[i] * coeff[j - i]
                    for i in range(1, min(j + 1, len(P)))
                )
                / j
            )
        )
    return coeff


def high(flag, Y, x, y):
    A, d, r, c, q = map(S.sympify, flag)
    P = Y[3]
    k, ell = (Y[2] - 3 * A) / 2, (P - 3 * x) / 2
    chi = (5 * A * x - A * P - x * Y[2]) / 2 + Y[5] / 3 - Y[2] * P / 6
    D = [1, 0, A, x, d, chi, r, y, c]
    h = S.S.Half
    T = mul(power(Y, h, 18), power(D, -h, 18), 18)
    z = mul(power(D, 5 * h, 10), power(Y, -h, 10), 10)
    for j, v in enumerate(z):
        T[j + 8] = S.expand(T[j + 8] + v * q**2 / 2)
    T[16] = S.expand(T[16] - q**4 / 8)
    F = T[13]
    G = S.expand(T[17] + k * T[15] + ell * T[14])
    return D, k, ell, T, F, G


def structure():
    Y = [S.S.One, S.S.Zero, *V[2:]]
    D, _, _, T, F, G = high(eta, Y, x, y)
    assert S.expand(T[5] - D[5] - A * T[3] - x * T[2] + 2 * A * x) == 0
    assert F.coeff(V[13]) == G.coeff(V[17]) == S.S.Half
    assert not F.has(V[17], V[16]) and not G.has(V[16])
    assert (S.degree(F, y), S.degree(F, x)) == (1, 3)
    assert (S.degree(G, y), S.degree(G, x), S.degree(G.coeff(y), x)) == (2, 5, 2)
    U = F.coeff(y)
    assert U.coeff(x, 2) == S.Rational(-15, 16)
    assert U.coeff(x) == 3 * V[3] / 8 and U.diff(r) == S.Rational(3, 4)
    assert G.coeff(y, 2) == 3 * (V[3] - 4 * x) / 8
    assert S.expand(G.coeff(x, 5) + 21 * (11 * A - 3 * V[2]) / 64) == 0
    assert not U.has(V[13], V[17])
    # The second high row and the first are both affine in q^2.
    for f in (F, G):
        assert S.degree(f, q) == 2 and not f.coeff(q)
    print("universal high equations, two pivots and leading coefficients OK")


def coeffs(F, indices):
    P = S.Poly(F, X)
    return [P.nth(j) for j in indices]


def polynomial(coeff):
    return sum(y * X ** (len(coeff) - i - 1) for i, y in enumerate(coeff))


def sample():
    Y = [S.S.One, S.S.Zero] + [S.Integer(i**2 % 11 - 2) for i in range(2, 33)]
    Y[13], Y[17] = S.Rational(-48403, 64), S.Rational(14594649, 1024)
    return (1, 2, 3, 4, 5), Y


def check_at(flag, Y, x, y):
    dco, k, ell, T, F, G = high(flag, Y, x, y)
    assert F == G == 0
    A, _, _, _, q = flag
    assert x * q * (dco[5] - A * ell - x * k + 2 * k * ell) != 0
    L = X**4 + k * X**2 + ell * X
    S0 = -T[14] * X**2 - T[15] * X
    D = polynomial(dco)
    M0 = polynomial(T[:13])
    M = M0 + m
    N0 = q * D + (m * L + S0) / q
    P = M + N0
    Y0 = polynomial(Y)
    Z = Y0 - D * (M**2 - N0**2)
    cols = [D, P, P * X, P * X**2, P * X**4, -2 * D * N0 + 2 * m * P / q, Z]
    mat = S.Matrix([coeffs(f, J + W) for f in cols]).T
    A0 = mat[:6, :6]
    assert all(not v.has(m) for v in A0[:5, :])
    det = S.factor(A0.det(method="domain-ge"))
    assert det == S.Rational(54587509, 2048)
    solution = A0.inv() * mat[:6, 6]
    pred = (mat[6:, 6] - mat[6:, :6] * solution).applyfunc(S.expand)
    out = S.Matrix([Y[32 - i] for i in W]) - pred
    assert [S.degree(v, m) for v in out] == [2, 2, 2, 3, 3, 3]
    minor = S.Matrix([[out[i].coeff(m, j) for j in (1, 2, 3)] for i in (0, 1, 5)]).det()
    assert minor != 0
    rr, v0, v1, v2, v4, a = solution
    V0 = v0 + 2 * m * a / q
    actual = S.expand(
        D * (M**2 - (N0 + a) ** 2)
        + (P + a) * (v4 * X**4 + v2 * X**2 + v1 * X + V0)
        + (rr + a**2) * D
    )
    indices = [*range(17, 33), 15, *J]
    assert coeffs(actual, indices) == [Y[32 - j] for j in indices]
    assert coeffs(actual, W) == list(out)
    print("readout determinant", det, "three-row minor", minor)
    print("generic guard, all six degrees and complete polynomial readback in m OK")


if __name__ == "__main__":
    structure()
    check_at(*sample(), S.Integer(2), S.Integer(3))
