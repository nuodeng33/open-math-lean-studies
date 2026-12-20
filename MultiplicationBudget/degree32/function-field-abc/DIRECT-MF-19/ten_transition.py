"""Additional identities for TEN-TRANSITION.md. Run python -B ten_transition.py."""

import sympy as sp
from tilted_ten import K, S, b, v

if not __debug__:
    raise RuntimeError("Enable assertions.")


def turned():
    # x-vectors here are the reciprocal-polynomial coefficients.
    y = S[3]
    for j in (11, 12, 13, 15):
        assert K[j].derivative(18 + 15 - 8) == (
            v * (y + b) / 4 if j == 15 else -v / 2 if j == 12 else 0
        )
        assert K[j].derivative(18 + 15 - 5) == (-v / 2 if j == 15 else 0)
    assert (K[5] - y * K[2]).derivative(4 + 5 - 2) == S[0] / 2
    print("Four exact shape shifts and the J pivot OK")


def slopes():
    m, n, s, y, B, v0 = sp.symbols("m n s y B v")
    d = 1 / v0
    W = m - d * n
    b0 = (y - B) / 4
    w = 2 * m * v0 / s
    h = d * s * w * w
    E = W - 2 * d * s * w
    z8 = h + 2 * d * n * w + E * w
    z5 = h * (y - 2 * b0) + 2 * d * n * w * (y - 3 * b0) + E * w * (y - 3 * b0)
    assert sp.cancel(2 * (y - 3 * b0) * d * s * w + B * d * n + E * B - y * m) == 0
    dG = v0 * z8 / 2
    dI = v0 * (z5 - (y + B) * z8 / 2) / 2
    assert sp.cancel(dG + m * v0 * (m * v0 - n) / s) == 0
    assert sp.cancel(dI - b0 * m * v0 * (3 * m * v0 - n) / s) == 0
    print("S2 and R6 simultaneous transition OK")


def raw_coeffs():
    """Long division at infinity before reading S2, with both b charts."""
    t, x, y, z, r, b, g, u5, u6 = sp.symbols("t x y z r b gamma U5 U6")
    # Coefficients in reverse order. Quotient through degree 1.
    U = [t, 0, 1, t * (y - b), g, y - 2 * b + t * (z - x * (y - b)), u6, u5]
    M = [1, 0, x, y, sp.Symbol("S12"), z, sp.Symbol("S10"), sp.Symbol("S9")]
    L = {}
    for k in range(8):
        L[8 - k] = sp.expand(
            sum(U[j] * U[k - j] for j in range(k + 1))
            - sum(M[j] * L[8 - k + j] for j in range(1, k + 1))
        )

    def at(i, k, turn):
        a = L[i].subs(b, t * r) if turn else L[i]
        return sp.expand(a).coeff(t, k)

    assert [at(i, 0, False) for i in (4, 1)] == [1, y - 4 * b]
    assert [at(i, 1, False) for i in (6, 3)] == [2, 2 * y - 6 * b]
    assert [at(i, 2, False) for i in (8, 5)] == [1, y - 2 * b]
    assert sp.expand(at(1, 1, False) - 2 * (u5 - x * y - b * g + 4 * b * x)) == 0
    phi = u5 - y * g
    J = phi + x * y - z
    for k, c in ((1, -4 * r), (2, 2 * J - 3 * (2 * r + J))):
        i = 1 if k == 1 else 3
        assert (
            sp.expand(
                at(i, k, True) - y * at(i + 3, k, True) - phi * at(i + 5, k, True) - c
            )
            == 0
        )
    print(
        "Raw convolution: at fixed b the S2 ratio is y-4b, at moving b the jet is -4r."
    )


def cubic():
    m, Z, J, C, n, w, D, s = sp.symbols("m Z J C n w D sigma")
    T, W = sp.symbols("T W")
    h = D * s * w**2
    U = w * (m - D * n)
    V = w * (m + D * n)
    z0 = Z - 2 * D * n * w - h - (T + J) * W
    u0 = U - 2 * h - T * W
    c0 = C - (2 * J - 3 * T) * h + 2 * T**2 * W + 2 * (T - J) * D * n * w
    assert sp.expand(z0 - u0 - (Z - V + h - J * W)) == 0
    assert sp.expand(c0 + T * z0 + (T - J) * u0 - (C - J * V + T * (Z + U))) == 0
    res = sp.expand(J * (U - 2 * h) * (Z + U) - (J * V - C) * (Z - V + h))
    assert (
        sp.expand(
            res
            - C * Z
            + (C * (m + D * n) + 2 * J * D * n * Z) * w
            - (2 * J * (m * m + D * D * n * n) - D * s * (2 * J * Z - C)) * w**2
            + J * D * s * (3 * m - D * n) * w**3
        )
        == 0
    )
    g = res.subs(n, 0)
    assert sp.discriminant(g, w) != 0
    assert sp.resultant(g, Z + m * w, w) != 0
    for bad in (T, T + J, T + 2 * J, 2 * T + J, T - J):
        lead = sp.cancel(bad.subs(T, (J * V - C) / (Z + U))).as_numer_denom()[0]
        assert sp.resultant(g, lead.subs(n, 0), w).expand() != 0
    print("Fixed-slope cubic including the derivative of the moving flag OK.")


if __name__ == "__main__":
    turned()
    raw_coeffs()
    slopes()
    cubic()
