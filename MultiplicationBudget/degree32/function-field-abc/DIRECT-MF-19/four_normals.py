"""FOUR-NORMALS.md. Identity checks over the rationals using SymPy."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def fixed():
    t = sp.Symbol("t")
    u, b, a, r = sp.symbols("u b a r")
    # P_2, P_3 are affine. Equation (2) gives [t^2] P_4.
    p2 = a + u * t
    p3 = r + b * t
    p4 = sp.Symbol("s") + sp.Symbol("r4") * t - u**2 * t**2 / 2
    h6 = sp.expand(2 * p2 * p4 + p3**2)
    assert h6.coeff(t, 3) == -(u**3)
    assert h6.subs(u, 0).coeff(t, 2) == b**2
    # Allow a different scale on the marker at infinity.
    k, f2, f3, b_inf = sp.symbols("k f2 f3 b_inf")
    da, db = (k - 1) * f2, (k - 1) * f3
    assert sp.expand(da * f3 + db * f2 - 2 * (k - 1) * f2 * f3) == 0
    p3 = (k - 1) * b_inf / 2
    dp2 = (k + 1) * f2 / 2
    assert (
        sp.factor(4 * (p3 * dp2 - k * b_inf * da / 2)) == -((k - 1) ** 2) * b_inf * f2
    )
    print("Fixed v, common four-point elimination and point at infinity OK.")


def varying():
    v = sp.Symbol("v")
    A, B, C = sp.symbols("A B C")
    a1, b1, c1 = sp.symbols("a1 b1 c1")
    r = [0, 0, *sp.symbols("r2:10")]
    a = A + a1 * v - r[2] / v
    b = B + b1 * v - r[3] / v
    c = C + c1 * v - (r[4] + A * r[2]) / v + r[2] ** 2 / v**2

    # X/e = D(1+rho/v), at degrees >=5, multiplied by v^3.
    def row(i):
        return sp.Poly(
            sp.cancel((r[i] + a * r[i - 2] + b * r[i - 3] + c * r[i - 4]) * v**2), v
        )

    for i in range(5, 10):
        assert row(i).degree() <= 3
        assert row(i).nth(0) == r[2] ** 2 * r[i - 4]
    assert row(6).nth(1).subs(r[2], 0) == -(r[3] ** 2)
    assert row(8).nth(1).subs({r[2]: 0, r[3]: 0}) == -(r[4] ** 2)
    assert row(5).nth(1) == -2 * r[2] * r[3]
    assert row(7).nth(1).subs(r[3], 0) == -r[2] * r[5]
    assert row(5).nth(2).subs({r[3]: 0, r[5]: 0}) == B * r[2]
    assert row(9).nth(1).subs({r[3]: 0, r[5]: 0}) == -r[2] * r[7]
    print("Degrees 5 to 9 of the line relation OK.")

    tau, s1, s2, T = sp.symbols("tau s1 s2 T")
    aa, bb, cc = sp.symbols("aa bb cc")

    def check_ratio(f, coeff):
        # Check f_odd = f_even * requested ratio modulo T^8.
        f = sp.expand(f)
        even = sum(f.coeff(T, i) * T**i for i in range(0, 8, 2))
        odd = sum(f.coeff(T, i) * T**i for i in range(1, 8, 2))
        rhs = sum(d * T**i for i, d in zip((3, 5, 7), coeff))
        rel = sp.expand(odd - even * rhs)
        assert all(not rel.coeff(T, i) for i in range(8))

    check_ratio(
        1 + aa * T**2 + bb * T**3 + cc * T**4, [bb, -bb * aa, bb * (aa**2 - cc)]
    )
    check_ratio(
        1 + aa * T**2 + bb * T**3 + cc * T**4 - v * T**5 * (tau + s1 * T + s2 * T**2),
        [bb, -aa * bb - v * tau, bb * (aa**2 - cc) + v * tau * aa - v * s2],
    )
    p20, p30, p40, p41, p4m = sp.symbols("p20 p30 p40 p41 p4m")
    p2 = p20 + a1 * v / 2 + r[2] / (2 * v)
    p3 = p30 + b1 * v / 2
    # The other order-four terms in (2) lie in degrees -1 through 1.
    p4 = p40 + p41 * v + p4m / v - p2**2 / 2
    assert sp.expand(p4).coeff(v, -2) == -(r[2] ** 2) / 8
    diff5 = sp.expand(-p3 * p2 + (a * b1 * v + v * tau) / 2)
    diff7 = sp.expand(
        p3 * (p2**2 - p4) - (b1 * v * (a**2 - c) + v * tau * a - v * s2) / 2
    )
    assert diff5.coeff(v, -1) == -r[2] * p30 / 2
    assert diff5.coeff(v, 2) == a1 * b1 / 4
    diff7 = diff7.subs({p30: 0, a1: 0})
    assert diff7.coeff(v, -1) == 3 * b1 * r[2] ** 2 / 16
    assert all(sp.Poly(sp.expand(v * d), v).degree() <= 3 for d in (diff5, diff7))
    print("Odd/even ratios and the final nonzero coefficient OK.")


if __name__ == "__main__":
    fixed()
    varying()
