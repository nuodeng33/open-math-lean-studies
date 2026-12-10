import sympy as sp

s, z = sp.symbols("s z")
q = 1 - s
h = q / 2 - z
a = 3 * h / 2
moment = q * (1 - z) ** 4 / 4
moment_prime = -q * (1 - z) ** 3
J = 2 * q * moment / (9 * h)
D = q / 2 + 2 * s**2 + 2 * s * q * z
stationary = s * q * z**2 + (q / 2 + 2 * s**2) * z - q**2 / 4

# Coefficients after minimizing in the slope and bias coordinates.
u_z = -(-2 * q * moment_prime / 3 - 3 * J) / D
u_a = -3 * J / q - 3 * u_z / 2
fourth = J * (1 - 2 * a**2) + q * a * moment - 3 * J**2 / q - D * u_z**2 / 2
fifth = (
    J * (2 * a**3 - 2 * a) - 4 * q * a**2 * moment / 3
    + (-4 * J * a + q * moment) * u_a + q * a * moment_prime * u_z
    - q**2 * (1 - z) ** 2 * u_z**2 + s * q * u_z**3 / 3
)


def interval(expr, box):
    if expr in box:
        return box[expr]
    if expr.is_Rational:
        return expr, expr
    if expr.is_Add:
        ranges = [interval(arg, box) for arg in expr.args]
        return sum(lo for lo, _ in ranges), sum(hi for _, hi in ranges)
    if expr.is_Mul:
        lo = hi = sp.S.One
        for arg in expr.args:
            a, b = interval(arg, box)
            lo, hi = min(lo*a, lo*b, hi*a, hi*b), max(lo*a, lo*b, hi*a, hi*b)
        return lo, hi
    base, exponent = expr.as_base_exp()
    assert expr.is_Pow and exponent.is_Integer
    lo, hi = interval(base, box)
    if exponent < 0:
        assert lo * hi > 0
    bounds = [lo**exponent, hi**exponent]
    if exponent > 0 and lo <= 0 <= hi:
        bounds.append(sp.S.Zero)
    return min(bounds), max(bounds)


def bias_box(s_value):
    lo, hi = sp.S.Zero, (1 - s_value) / 2
    f = stationary.subs(s, s_value)
    for _ in range(35):
        m = (lo + hi) / 2
        if f.subs(z, m) > 0:
            hi = m
        else:
            lo = m
    return {s: (s_value, s_value), z: (lo, hi)}


def check_local_identities():
    x, t, A, r, importance = sp.symbols("x t A r importance")
    slope = 1 + t * A
    delta = sp.integrate(x**2 - ((slope - 1)*x - r)**2, (x, 0, r/slope))
    assert sp.cancel(delta + (slope + 1) * r**3 / (3 * slope**2)) == 0

    raw = importance * (1 - 2/slope + t**2/slope**2) - q*t*(slope+1)*moment/(3*slope**2)
    terms = sp.series(raw, t, 0, 4).removeO().expand()
    expected = (
        -importance + (2*importance*A - 2*q*moment/3)*t
        + (importance*(1 - 2*A**2) + q*A*moment)*t**2
        + (importance*(2*A**3 - 2*A) - 4*q*A**2*moment/3)*t**3
    )
    assert sp.expand(terms - expected) == 0
    unprofiled = q*(A**2/3 + A*(z - q/2) + z**2 - q*z + q/3) + s**2*z**2 + s*q*z**3/3
    hessian = sp.hessian(unprofiled, (A, z))
    residual = hessian * sp.Matrix([u_a, u_z]) + sp.Matrix([2*J, -2*q*moment_prime/3])
    assert all(sp.cancel(entry) == 0 for entry in residual)
    assert sp.cancel(sp.diff(unprofiled, z).subs(A, a) - stationary) == 0


def main():
    check_local_identities()
    numerator = sp.fraction(sp.cancel(fourth))[0]
    remainder = sp.rem(numerator, stationary, z)
    projected = sp.resultant(sp.fraction(sp.cancel(remainder))[0], stationary, z)
    factors = sp.factor_list(projected, s)[1]
    nonboundary = [sp.Poly(p, s) for p, _ in factors if p.subs(s, 0) and p.subs(s, 1)]
    interior = [p for p in nonboundary if p.count_roots(0, 1)]
    assert len(interior) == 1 and interior[0].degree() == 13
    poly = interior[0]
    s_box = (sp.Rational(815684, 10**7), sp.Rational(815685, 10**7))
    assert poly.count_roots(0, 1) == poly.count_roots(*s_box) == 1
    assert interval(fourth, bias_box(sp.Rational(2, 25)))[1] < 0
    assert interval(fourth, bias_box(sp.Rational(9, 100)))[0] > 0
    z_box = (sp.Rational(4185139, 10**7), sp.Rational(4185147, 10**7))
    lo, hi = z_box
    assert interval(stationary, {s: s_box, z: (lo, lo)})[1] < 0
    assert interval(stationary, {s: s_box, z: (hi, hi)})[0] > 0
    v5 = interval(fifth, {s: s_box, z: z_box})
    assert -sp.Rational(9, 100) < v5[0] <= v5[1] < -sp.Rational(8, 100)
    example = bias_box(sp.Rational(1, 10))
    variance = q * (1 + 3*s) / 12
    H_minus = q*variance + q*h**2/4 + s**2*z**2 + s*q*z**3/3
    assert interval((variance - H_minus) / 2, example)[0] > 0
    assert interval(3*h*variance - 2*q*moment/3, example)[1] < 0
    print("I=1, S=1/10: positive local threshold and negative cubic, giving a first-order region.")
    print("O51 equality boundary: quartic has exactly one interior zero on the cubic locus.")
    print("S in (0.0815684, 0.0815685); quintic there lies in (-0.09, -0.08).")
    print("Exact projected polynomial:", poly.as_expr())


if __name__ == "__main__":
    main()
