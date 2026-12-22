"""Independent exact identities for bounded corrected pencils."""

import sympy as S


def square(r, s, x, y, u, v, h):
    return S.Matrix(
        [
            r * r,
            2 * r * x,
            2 * r * y,
            2 * s * x - u * s * s,
            2 * s * y - v * s * s,
            2 * x * y - h * s * s,
        ]
    )


def zerop(z):
    if isinstance(z, S.MatrixBase):
        assert all(S.cancel(x) == 0 for x in z)
    else:
        assert S.cancel(z) == 0


def verify():
    r, s, x, y, u, v, h = S.symbols("r s x y u v h")
    p, a, b, c, d, e, k, L = S.symbols("p a b c d e k L")
    f = c - a * k + u * p * k * k
    g = a * d + a * v * p * k * k - 2 * p * k * (e + h * p * k * k)
    R = S.cancel(S.resultant(f, g, k) / p**2)
    assert S.denom(R) == 1 and S.Poly(R, p, a, c, d, e).is_homogeneous
    assert S.Poly(R, p, a, c, d, e).total_degree() == 5
    zerop(R.subs(p, 0) - a**4 * d * (u * v - 2 * h))
    zerop(R.subs(a, 0) - 4 * c * p**2 * (h * c - u * e) ** 2)
    qr = square(r, s, x, y, u, v, h)
    zerop(R.subs(dict(zip((p, a, b, c, d, e), qr))))
    # A degree-nine square-free specialization over the rational numbers.
    V = (
        square(1, 2, 1, -1, 1, 3, 1) * L**2
        + S.Matrix([3, 1, 4, 1, 5, 9]) * L
        + S.Matrix([2, 6, 5, 3, 5, 8])
    )
    poly = S.Poly(R.subs({u: 1, v: 3, h: 1}).subs(dict(zip((p, a, b, c, d, e), V))), L)
    assert poly.degree() == 9 and S.gcd(poly, poly.diff()).degree() == 0
    assert all(S.gcd(poly, S.Poly(V[t], L)).degree() == 0 for t in (0, 1))
    print("projected resultant", poly.all_coeffs(), "simple and coprime to p,a")
    # Projection and tangent examples.
    Z = S.Symbol("Z")
    u1 = 2 * x / u - s
    e1 = v * x * (s + u1) - h * (s * s + s * u1 + u1 * u1)
    q1 = square(r, s, x, (e1 + h * s * s) / (2 * x), u, v, h)
    q2 = square(r, u1, x, (e1 + h * u1 * u1) / (2 * x), u, v, h)
    zerop((q1 - q2).extract([0, 1, 3, 4, 5], [0]))
    A = square(r, s, x, y, u, v, h).jacobian([r, s, x, y])
    J = A.subs({x: 0, y: 0}).row_join(A.subs({x: 0, y: 0, s: -s}))
    assert J.subs({r: 1, s: 1, u: 1, v: 3, h: 1}).rank() == 6
    x1 = (c + u * s * s) / (2 * s)
    y1 = (d + v * s * s) / (2 * s)
    x2 = (c + u * Z * Z) / (2 * Z)
    y2 = (d + v * Z * Z) / (2 * Z)
    zerop(x1 * y2 - x2 * y1 - (v * c - u * d) * (Z**2 - s**2) / (4 * s * Z))
    zerop(1 / s - (x1 / x2) / Z - u * (Z**2 - s**2) / (s * (c + u * Z**2)))
    print("two finite lifts and transverse determinant PASS")
    # Cone identities.
    f1, f2, t1, t2 = S.symbols("f1 f2 t1 t2")
    dp = f1 * f1 * t1 - f2 * f2 * t2
    dq = f1 * t1 - f2 * t2
    dr = t1 - t2
    zerop(dp * dr - dq * dq + t1 * t2 * (f1 - f2) ** 2)
    zerop(dp - (f1 + f2) * dq + f1 * f2 * dr)
    zerop((dq - f2 * dr) / (f1 - f2) - t1)
    zerop((dq - f1 * dr) / (f1 - f2) - t2)
    print("cone secants PASS")
    # VII: Laurent jets of the two reciprocals.
    T, b1, b2, p1, q2, E, dt = S.symbols("T b1 b2 p1 q2 E dt")
    R1 = r + p1 * T**3
    R2 = r
    rho1 = T
    rho2 = R2 / (b + dt * T**3 - R1 / T)

    def series(t, n=4):
        return S.series(t, T, 0, n).removeO().expand()

    rho2 = series(rho2)
    zerop(series(rho2, 3) + T + b * T**2 / r)

    def ray(rho, rr, d0, e0):
        B = d0 / 2 + v * d0**2 * rho**2 / 8
        C = (e0 + h * B**2 * rho**2) / 2
        return series(2 * rr * C * rho), series((2 * B * C - u * B**2) * rho**2)

    A1, C1 = ray(rho1, R1, d + b1 * T**3, E * T**2 + b2 * T**3)
    A2, C2 = ray(rho2, R2, d, E * T**2)
    zerop(A1 - A2 - 2 * r * (E + h * d**2 / 4) * T**3)
    zerop(C1 - C2 - u * d**2 * b / (2 * r) * T**3)
    print("cubic reciprocal escape PASS")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify()
