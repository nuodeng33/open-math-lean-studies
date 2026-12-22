"""Symbolic identities for OBLIQUE-RIGIDITY, independent of numerical points.
Requires sympy. Run with assertions enabled.
"""

from sympy import div, expand, symbols

if not __debug__:
    raise RuntimeError("enable assertions")

x, t, m, a, b, c, d, l, f, g, h, i, j, V, y = symbols("x t m a b c d l f g h i j V y")
T = x**14 + f * x**12 + g * x**11 + h * x**10 + i * x**9 + j * x**8
C = x**8 + 2 * t * x**7 + m * (x**6 + a * x**5 + b * x**3)
Q = x**4 + t * x**3


def leading(T, low, degree):
    """Monic division. Keep quotient entries down through row three."""
    D = expand(low + x**degree)
    hi = 14 - degree
    P = {}
    for k in range(hi, 2, -1):
        P[k] = expand(
            T.coeff(x, k + degree)
            - sum(P[j] * D.coeff(x, k + degree - j) for j in range(k + 1, hi + 1))
        )
    return P


def projection(f, k):
    return expand(f).coeff(x, k)


def check_47():
    r, u = symbols("r u")
    P = leading(expand(T - u * l**3 * C), -3 * t * x + l, 2)
    b2 = P[10] - m - 2 * t**2
    b1 = P[9] - m * (a + t) - 2 * t * b2
    diff = sum(P[k] * x**k for k in P) - C * (Q + b2 * x**2 + b1 * x)
    A = expand(projection(diff, 7) - 2 * t * projection(diff, 8))
    err = expand(A - ((2 * a - 3 * t) * m**2 + (a + 2 * t) * m * l + 7 * t * l**2))
    assert expand(err.subs(m, r * l)).as_poly(l).degree() <= 1
    assert expand(P[7] - 2 * t * P[8] - 7 * t * l**2).as_poly(l).degree() <= 1
    assert expand(P[8] - l**2).as_poly(l).degree() <= 1
    assert expand(P[6] + (1 + u) * l**3).as_poly(l).degree() <= 2
    assert (
        expand(P[5] - a * P[6] - ((a - 5 * t) * u + a - 12 * t) * l**3)
        .as_poly(l)
        .degree()
        <= 2
    )
    assert not expand(
        expand(A.subs({m: r * l, a: 5 * t - 7 * t / r})).coeff(l, 2)
        - 7 * t * r * (r - 1)
    )
    print("47: highest residuals and signed ratio r=1")


def check_48():
    A, B, L = symbols("A B L")
    P = leading(T, t * x**3 + A * x**2 + B * x + L, 4)
    p = expand(m * (a - 5 * t) + 2 * t * V + 12 * t**3)
    B0 = 4 * t * A - 3 * t * f + g - 15 * t**3 - m * (a - 5 * t)
    L0 = expand((P[6] + L - m * (P[8] - V)).subs(B, B0))
    expr = lambda u: expand(u.subs({B: B0, L: L0}).subs({A: m * i0, a: -2 * t + y / m}))
    i0 = symbols("i0")
    _, rem = div(C, x**4 + t * x**3 + A * x**2 + B * x + L, x)
    rem3 = expr(expand(rem).coeff(x, 3))
    assert rem3.coeff(m, 2) == expand(7 * t * (i0**2 + 2 * i0 - 1))
    assert expr(P[7] - 2 * t * P[6] / m - p) == 0
    assert expr(P[8] - P[6] / m - V) == 0
    F = expr(P[5] - a * P[6] - c * p)
    G = expr(P[3] - t * P[4] - b * P[6] - d * p)
    R = expr(c * p / m + 6 * t**2 * a - (a + 2 * t) * (V + 6 * t**2 - m) - b)
    assert (
        F.coeff(m, 2) == expand(7 * t * i0 * (i0 + 2))
        and F.coeff(i0, 2) == 7 * t * m**2
    )
    J = expand(G - m * (1 - i0) * F + 2 * t**2 * F + i0 * m**2 * R)
    assert not J.has(i0)
    assert not F.coeff(i0).has(V)
    assert F.as_poly(V).degree() <= 1 and J.as_poly(V).degree() <= 1
    assert J.coeff(m, 2) == expand(7 * t * (2 * V - c - f - 3 * t**2))
    for v, n in [(F, 2), (R, 0), (J, 2), (rem3, 2)]:
        assert all(term.as_powers_dict()[m] <= n for term in v.as_ordered_terms())
    print("48: common elimination of the two reciprocal sizes")


def check_45():
    z, r, q, p, L = symbols("z r q p L")
    H = (
        x**12
        + 3 * t * x**11
        + p * x**10
        + q * x**9
        + z * x**8
        + r * (x**7 + c * x**5 + d * x**3)
    )
    W = expand(H * (H + L * C))
    expected = {
        22: 2 * p + 9 * t**2,
        21: 2 * q + 6 * t * p,
        20: 2 * z + 6 * t * q + p**2 + L,
        19: 2 * r + 6 * t * z + 2 * p * q + 5 * t * L,
        18: 6 * t * r + 2 * p * z + q**2 + L * (m + p + 6 * t**2),
        17: 2 * c * r + 2 * p * r + 2 * q * z + L * (m * (a + 3 * t) + q + 2 * t * p),
        16: 6 * t * c * r
        + 2 * q * r
        + z**2
        + L * (m * (p + 3 * t * a) + z + 2 * t * q),
        15: 2 * d * r
        + 2 * c * p * r
        + 2 * z * r
        + L * (m * (q + p * a + b) + r + 2 * t * z),
    }
    for k, val in expected.items():
        assert expand(W.coeff(x, k) - val) == 0
    for Y in (H * Q, C**2):
        assert expand(projection(Y, 15) - 4 * t * projection(Y, 16)) == 0
    print("45: all eight coefficients and the low cancellation")


if __name__ == "__main__":
    check_47()
    check_48()
    check_45()
    print("PASS")
