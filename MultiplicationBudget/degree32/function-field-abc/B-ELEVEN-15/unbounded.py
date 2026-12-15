"""Exact low-weight computations for the unbounded (a,k) chart of B11.
Run with assertions under Python 3.12 and SymPy 1.14. No external files.
"""

import sympy as S

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

A, d, r, c, U, T, s = S.symbols("A d r c U T s")
t, m, w, lam, mu, nu, u = S.symbols("t m w lam mu nu u")
half = S.Rational(1, 2)


def check_zero(expr):
    assert S.cancel(expr) == 0, expr


def coeffs(power):
    """sqrt(1+U*x^2+T*x^3+...) * (1+A*x+d*x^2+r*x^3+c*x^4)^power.

    Keep weights at most three in the first factor. Higher weights
    cannot contribute to the jets computed here.
    """
    C = [S.S.One, A, d, r, c]
    y = [S.S.One]
    for i in range(1, 14):
        y.append(
            S.expand(
                sum(
                    ((1 + power) * j - i) * C[j] * y[i - j]
                    for j in range(1, min(i, 4) + 1)
                )
                / i
            )
        )
    return [
        S.expand(
            y[i]
            + (half * U * y[i - 2] if i >= 2 else 0)
            + (half * T * y[i - 3] if i >= 3 else 0)
        )
        for i in range(14)
    ]


f, g, theta = coeffs(-half), coeffs(half), coeffs(-3 * half)[3]
R = 2 * f[7]
P = 2 * (f[8] + A * f[7])
Q = 2 * (f[9] + A * f[8] + d * f[7])
G = g[11]
F = -2 * (g[13] + (g[1] - 2 * A) * g[12] + (g[2] - 2 * A * g[1] + 3 * A**2 - 2 * d) * G)


def lowest(poly, expected):
    """Set c=1 and keep precisely the lowest possible weight."""
    out = S.S.Zero
    for (i, j, k, l, n), v in S.Poly(poly.subs(c, 1), A, d, r, U, T).terms():
        degree = i + 2 * j + 3 * k + 2 * l + 3 * n
        assert degree % 4 == expected
        if degree == expected:
            out += v * A**i * d**j * r**k * U**l * T**n
    return out


def verify():
    # The projective direction with k nonnegligible cannot solve theta=0.
    theta_s = theta.subs({A: 1, d: -s, r: s**2, U: 0, T: 0})
    check_zero(16 * theta_s + 35 + 60 * s + 24 * s**2)
    check_zero(theta_s.subs(s, -1) - S.Rational(1, 16))
    check_zero(theta_s.subs(s, -S.Rational(3, 4)) + S.Rational(7, 32))
    print("k-direction theta at -1, -3/4: 1/16, -7/32")

    R3, P0, Q1, G3, F1 = [
        lowest(poly, degree)
        for poly, degree in [(R, 3), (P, 0), (Q, 1), (G, 3), (F, 1)]
    ]
    check_zero(16 * R3 - (35 * A**3 - 60 * A * d + 24 * r + 12 * A * U - 8 * T))
    check_zero(8 * G3 - R3)
    check_zero(theta + R3)
    check_zero(4 * P0 - 3)
    check_zero(8 * Q1 + 9 * A)
    check_zero(2 * F1 - A)
    print("c=1: R3=8G3=-theta, P0=3/4, Q1=-9A/8, F1=A/2")

    D = 1 + A * w
    # In the first four equations use w=k/a, m=1/a. Only the jets
    # displayed above are needed for the Jacobian with respect to A,d,r,w.
    Y = S.Matrix(
        [
            A + w * d + m * R3 - lam * t * D,
            d + w * r + m * P0 - mu * t**2 * D,
            r + w + m * Q1 - nu * t**3 * D,
            w * (4 + 3 * A * w) / 8 + 2 * m**2 * G3 + u**2 * t**23 * m**4 / D**2,
        ]
    )
    Y = Y.subs({U: U * t**2, T: T * t**3})
    J = Y.jacobian([A, d, r, w]).subs({A: 0, d: 0, r: 0, m: 0, w: 0, t: 0})
    assert J == S.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1], [0, 0, 0, half]])
    check_zero(J.det() - half)
    sub = {
        A: lam * t,
        d: mu * t**2 - m * P0,
        r: nu * t**3 - m * Q1.subs(A, lam * t),
        U: U * t**2,
        T: T * t**3,
    }
    H3 = (R3 - 2 * m * F1).subs(sub)
    C = (35 * lam**3 - 60 * lam * mu + 24 * nu + 12 * lam * U - 8 * T) / 16
    check_zero(H3 - C * t**3 - 7 * half * lam * m * t)
    m0 = -2 * C / (7 * lam)
    G0 = G3.subs(sub).subs(m, m0 * t**2)
    check_zero(G0 - lam * m0 * t**3 / 8)
    w7 = -4 * m0**2 * t**4 * G0
    check_zero(w7 + half * lam * m0**3 * t**7)
    check_zero(u * t * w7 - 4 * u * C**3 * t**8 / (343 * lam**2))
    print("normal determinant 1/2, reduced m pivot 7*lambda/2")
    print("h(t) leading coefficient 4*u*C^3/(343*lambda^2) at t^8")


if __name__ == "__main__":
    verify()
