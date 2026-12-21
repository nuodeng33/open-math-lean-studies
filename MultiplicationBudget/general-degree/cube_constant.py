"""Symbolic leading coefficients and signs for the constant-dominant octic."""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")
R = s.Rational
d, e, U, D, h, a4, b2, b1 = s.symbols("d e U D h a4 b2 b1")
alpha = s.Symbol("alpha")
m = s.Symbol("m")
x = s.Symbol("x")


def jet(expr, n):
    return s.series(expr, x, 0, n + 1).removeO().expand()


def main():
    A0 = (15 - 4 * m) / 32
    A1 = 3 * (40 * m - 19) / 2048
    A2 = 5 * (672 * m * m - 2660 * m + 437) / 458752
    assert s.gcd(A1 + A0**2 / 6, A2 - 5 * A0**3 / 54) == 1
    # Reversed series of L, psi and Z, through relative drop seven.
    l = 1 + d * x**2 + e * x**3
    psi = l + U * x**2 + D * x**3
    H = l * psi + a4 * psi * x**4 + b2 * x**6 + b1 * x**7 + h * x**5
    # Constant and negative terms do not affect the indicated coefficients:
    # M^0 at p^3 uses weights <=3, at p^2 <=7 and Phi at p^4 <=5.
    F2 = jet(l * psi**2 / H, 7)
    F3 = jet(l * psi**3 / H**2, 3)
    Q4 = jet(l * psi**4 / H**2, 5)
    assert F2.coeff(x, 2) == d + U and F2.coeff(x, 3) == e + D
    assert F2.coeff(x, 6).expand() == -a4 * U - b2
    assert F2.coeff(x, 7).expand() == -a4 * D - b1 + h * d
    assert F3.coeff(x, 2) == U and F3.coeff(x, 3) == D
    assert s.expand(Q4.coeff(x, 5).subs(h, 0) - 2 * U * D) == 0
    assert s.binomial(-R(1, 3), 2) == R(2, 9)
    assert s.binomial(-R(1, 3), 3) == -R(14, 81)
    assert 6 * s.binomial(R(2, 3), 4) == -R(14, 81)
    # Exact reductions of the two equations for the asymptotic beta/h ratio.
    E1, E2, p, beta, g, tq = s.symbols("E1 E2 p beta g tq")
    H0 = (3 * p * beta / 2 - 6 * E1 - 9 * g / 8) / p**2
    C = (
        4 * E2 / 3
        + R(2, 9) * (-2 * p * E1 + tq)
        + R(4, 81) * (p**3 * H0 - 9 * p**2 * beta / 4 + 27 * p * g / 8)
    )
    assert (
        s.expand(
            C.subs({E2: 0, g: 0, tq: 3 * p**2 * beta / 2})
            - 8 * p**2 * beta / 27
            + 20 * p * E1 / 27
        )
        == 0
    )
    h0 = H0.subs({beta: 5 * E1 / (2 * p), g: 0})
    r = s.cancel((5 * E1 / (2 * p)) / h0)
    assert r == -10 * p / 9
    Jt = 2 * R(14, 9) * p**2 * (-R(28, 27)) * p**3
    Qm = -R(14, 81) * p**4
    theta = s.cancel(R(1, 4) + r * Qm / (2 * Jt))
    assert theta == R(37, 168)
    for u in (theta, R(1, 4)):
        disc = u**2 - 4 * (R(1, 3) - 4 * u / 3 + 3 * u * u / 2)
        print("z/t", u, "disc/t^2", disc)
        assert disc < 0
    print("all symbolic checks passed")


if __name__ == "__main__":
    main()
