"""Exact high stationary cone degrees. Only sympy is required."""

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")

m, C, r = sp.symbols("m C r")
Q = sp.Rational


def powers(k):
    N = 9 + 4 * k
    exponent = k - Q(3, 4)
    result = 0
    for j in range(N // 3 + 1):
        if (N - 3 * j) % 2:
            continue
        i = (N - 3 * j) // 2
        result += (
            sp.binomial(exponent, i + j) * sp.binomial(i + j, i) * m ** ((j - 1) // 2)
        )
    return sp.factor(result * Q(16, 77))


def phi_at():
    result = 0
    for j in range(1, 25 // 3 + 1, 2):
        for k in range((25 - 3 * j) // 4 + 1):
            i = (25 - 3 * j - 4 * k) // 2
            multinomial = sp.binomial(i + j + k, k) * sp.binomial(i + j, i)
            result += (
                sp.binomial(Q(1, 2), i + j + k)
                * multinomial
                * m ** ((j - 1) // 2)
                * C**k
            )
    return sp.factor(result)


def sturm():
    R0, R1, R2 = map(powers, range(3))
    E1 = R0**2 - R0 * C + 3 * C**2 / 8 + 2 * R1
    E2 = -(R0**3) + R0**2 * C - R0 * C**2 / 8 - C**3 / 8 + 2 * R2
    print("normalized residues", R0, R1, R2)
    print("xi", sp.factor(4 * R1 + 2 * R0**2 / 3))
    eta2 = Q(4, 7) * sp.binomial(-Q(3, 4), 3) * (r - 15 * (1 + r) / 11)
    b2 = Q(4, 7) * sp.binomial(Q(1, 4), 5) * (r - 19 * (1 + r) / 11)
    assert sp.simplify(4 * b2 + 2 * eta2**2 / 3 - (8 * r**2 + 24 * r + 27) / 768) == 0
    phi = phi_at()
    J = sp.Matrix([E1, E2]).jacobian([m, C]).det()
    S = sp.Poly(sp.resultant(E1, E2, C), m).clear_denoms(convert=True)[1].primitive()[1]
    assert S.degree() == 6 and S.count_roots(-sp.oo, sp.oo) == 4
    print("primitive resultant", S.as_expr())
    rem = sp.Poly(E2, C).rem(sp.Poly(E1, C))
    assert rem.degree() == 1
    a, b = rem.all_coeffs()
    c = sp.cancel(-b / a)
    boxes = [(-7119, -7118), (-2658, -2657), (-290, -289), (-272, -271)]
    for (left, right), expect in zip(
        boxes, [(1, 1), (-1, -1), (1, -1), (-1, -1)], strict=True
    ):
        l, u = Q(left, 1000), Q(right, 1000)
        assert S.count_roots(l, u) == 1 and S.eval(l) * S.eval(u) < 0
        signs = []
        for expression in [a, c, J.subs(C, c), phi.subs(C, c)]:
            num, den = sp.fraction(sp.cancel(expression))
            assert not sp.Poly(num, m).count_roots(l, u)
            assert not sp.Poly(den, m).count_roots(l, u)
            signs.append(sp.sign(expression.subs(m, l)))
        assert signs[1] == 1 and tuple(signs[2:]) == expect
        print("m", l, u, "sgn(J),sgn(Phi)", signs[2:])
    assert sp.discriminant(8 * r**3 - 8 * r**2 + r + 1, r) < 0
    print("PASS")


if __name__ == "__main__":
    sturm()
