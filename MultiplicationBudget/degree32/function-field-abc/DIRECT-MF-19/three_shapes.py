"""Exact coefficient checks for THREE-SHAPES.md.  Python 3 with SymPy."""

import sympy as s


def triangular():
    # For D_i=D0+v_i D1+v_i^2 D2 and C_i=D0-v_j v_k D2,
    # the second divided differences of the degree-d terms use these factors.
    z = s.symbols("v1:4")

    def dd(vals):
        return s.cancel(
            sum(
                vals[i] / s.prod(z[i] - z[j] for j in range(3) if i != j)
                for i in range(3)
            )
        )

    assert dd([t**2 for t in z]) == 1
    assert dd([s.prod(z) / t for t in z]) == 1
    assert dd([s.Integer(1)] * 3) == dd(z) == 0
    # At distinct scales solve for W_k and B_k in two equations.
    # For the mixed case P1 and P3/T^d the same matrix
    # results after the latter row is divided by its leading coefficient.
    v, u = s.symbols("v u")
    assert s.Matrix([[1, -v / 2], [1, -u / 2]]).det() == (v - u) / 2
    # Count all free variables after successive pivot equations.
    for d in (2, 3, 4):
        free = 25 + 12 + 3 - 6 - (d - 2)
        assert free - 2 - 8 - 2 <= 22
        if d == 4:
            assert free - 8 - 2 == 22
        mixed = 25 + 11 + 3 - (d - 2) - (6 - d) - (2 if d == 2 else 3)
        assert mixed - 8 - 2 - int(d == 2) == 22
    print("Divided differences, the two-scale pivot and dimension counts OK.")


def mixed_pivot():
    # Coefficients of r_i are a_i/2, B_i/2 at orders two and three.
    v, u, a1, a2, a3, b1, b2, b3, T = s.symbols("v u a1 a2 a3 b1 b2 b3 T")
    A1, A2, A3 = [aa * T**2 + bb * T**3 for aa, bb in ((a1, b1), (a2, b2), (a3, b3))]
    # L=C2/(r1+r2)-u*r1/(u-v), up to T^4.
    c2 = 1 + (u * A1 - v * A3) / (u - v)
    term = c2 * (s.Rational(1, 2) - (A1 + A2) / 8) - u * (1 + A1 / 2) / (u - v)
    term -= (s.Rational(1, 2) - u / (u - v)) * (1 + A3 / 2)
    coeff = s.expand((A1 - A2) * term).coeff(T, 5)
    assert s.cancel(s.diff(coeff, b3) - (a1 - a2) / 4) == 0
    print("Two equal v: fifth coefficient has pivot (a1-a2)/4.")


def equal_scales():
    T, r, d, f3, z, p, b, c, h, j = s.symbols("T r d f3 z p b c h j")
    # d is the slope of the cubic coefficient of D. The slope of its
    # quadratic coefficient has been normalized to one.
    assert (
        s.expand(
            2 * (r + s.Rational(1, 2)) * (f3 + d / 2) - r * (f3 + d) - f3 * (r + 1)
        )
        == d / 2
    )
    ts = (0, h, j)

    def P(t):
        return (
            1
            + (p + (r + s.Rational(1, 2)) * t) * T**2
            + z * T**3
            + (b + c * t - s.sympify(t) ** 2 / 8) * T**4
        )

    def den(t):
        return 1 + (d + r * t) * T**2

    poly = s.cancel(
        sum(P(t) ** 2 * s.prod(den(w) / (t - w) for w in ts if w != t) for t in ts)
    )
    assert s.expand(poly.coeff(T, 7) + z * (4 * r + 1) / 4) == 0
    poly = s.expand(poly.subs(r, -s.Rational(1, 4)))
    assert s.expand(poly.coeff(T, 9) - z * (p - 3 * d + 4 * c) / 8) == 0
    poly = s.expand(poly.subs(p, 3 * d - 4 * c))
    assert s.expand(poly.coeff(T, 6) - (16 * c - h - j - 4 * d) / 16) == 0
    assert s.expand(poly.coeff(T, 10).subs(c, (h + j + 4 * d) / 16)) == z**2 / 16
    print("Equal v: cubic slope and the four coefficients at 7,9,6,10 OK.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    triangular()
    mixed_pivot()
    equal_scales()
