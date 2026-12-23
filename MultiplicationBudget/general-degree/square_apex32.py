"""An endpoint section in the six-product A equations and its fold."""

import sympy as sp

from negative_a32 import acontrols
from quartic_windows32 import Q, eliminate, has_real_solution


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    variables, entries = acontrols()
    j, g, f, W, d, V, *others = variables
    b, c, w, x, y, z = others[6:]
    t = sp.Symbol("t")
    scaled = {key: 0 for key in others[:6]}
    scaled.update(
        {b: 0, c: c * t * t, w: w * t**3, x: x * t**4, y: y * t**5, z: z * t**6}
    )
    E = [v.xreplace(scaled).expand() for v in entries]
    # Last equation uses V, which stays nonzero at W=0.
    eq = sp.Matrix([E[0], E[2], W * E[9] - V * E[10], E[4], E[6], E[5], E[3]])
    at = {j: 0, g: 0, W: 0, V: -3 * f**2 / 2}
    point = {
        d: (x - c - sp.Rational(3, 8)) / (3 * f),
        w: 8 * f**3,
        y: f**3 / 2,
        z: (sp.Rational(3, 16) - c / 4 - x / 2) / 3,
        t: 1,
    }

    def val(q):
        return sp.factor(q.subs(at).subs(point))

    assert eq.applyfunc(val).is_zero_matrix
    assert [val(E[i]) for i in (7, 8, 9, 10, 11)] == [0, sp.Rational(1, 8), 0, 0, 0]
    assert sp.expand(val(E[12]) - 4 * (x - c)) == 0
    cols = g, f, W, d, V, t, z
    M = eq.jacobian(cols).applyfunc(val)
    assert sp.factor(M[:6, :6].det()) == 27 * f**9 / 4
    assert sp.factor(M.det()) == -81 * f**11 / 8
    inv = M.inv()
    first = (-inv * eq.diff(j).applyfunc(val)).applyfunc(sp.factor)
    assert first[2] == -3 * f
    lam = E[9] / (V * E[8])
    deriv = val(lam.diff(j)) + sum(
        val(lam.diff(col)) * v for col, v in zip(cols, first, strict=True)
    )
    assert sp.cancel(deriv) == 8
    A = 3 - 4 * c - 12 * x
    B = 9 - 8 * c - 8 * x
    assert not sp.cancel(first[-1] - (A * B - 384 * f**6) / (192 * f**3))
    print(
        "All seven rows vanish, first six pivot 27 f^9/4, full graph pivot -81 f^11/8"
    )
    print("Ordered derivatives of W, lambda, z:", first[2], 8, first[-1])

    rhs = []
    for p in eq:
        v = val(p.diff(j, 2)) + 2 * sum(
            val(p.diff(j, col)) * r for col, r in zip(cols, first, strict=True)
        )
        v += sum(
            val(p.diff(a, b)) * u * r
            for a, u in zip(cols, first, strict=True)
            for b, r in zip(cols, first, strict=True)
        )
        rhs.append(sp.factor(v))
    second = sp.factor(-(inv * sp.Matrix(rhs))[6] / 2)
    crit = sp.factor(second.subs(f**6, A * B / 384))
    numer = 704 * c**2 + 3712 * c * x - 2400 * c + 3776 * x**2 - 3984 * x + 1971
    assert not sp.cancel(crit + numer / (48 * B))
    disc = sp.discriminant(numer, x)
    assert not sp.expand(disc - 12288 * (256 * c * c + 543 * c - 1131))
    assert disc.subs(c, sp.Rational(7, 8)) < 0
    assert 8 * sp.Rational(7, 8) + 8 * sp.Rational(49, 360) < 9
    print("Fold coefficient:", crit)

    C, U, X, Y, Z = map(
        sp.Rational, ("843/1156", "15/289", "15/2312", "15/4624", "3/4624")
    )
    assert U == 16 * Y and U * Y > 2 * X * X and C > 0 and Z > 0
    assert 3 - 4 * C - 8 * X == 48 * Z
    assert (3 - 4 * C - 12 * X) * (9 - 8 * C - 8 * X) == 6 * U**2
    test = [0, 2 * C, U, X, Y, Z, 0, 0, 0, 0, 0]
    assert not has_real_solution(eliminate(), [Q(str(z)) for z in test])
    print("Strict B/C miss on the fold:", C, U, X, Y, Z)
    extra_inequality()
    print("PASS")


def extra_inequality():
    # At the fold, normalize the common root to s=1 and write X=-u.
    # Average the two squared window inequalities at opposite d.
    from math import comb

    u, z, r = sp.symbols("u z r")
    d = 3 + 8 * u - 48 * z
    t = -u / d**2
    v = r / (16 * d)
    R2 = (4 * u + 48 * z) * (3 - 8 * u + 96 * z) / (6 * d**3)
    n0 = 1 + 8 * r + 48 * t + 96 * v + 16 * r * r
    m0 = 7 + 14 * r + 84 * t + 24 * v + 16 * r * r
    k0 = 7 + 42 * r + 252 * t + 360 * v + 72 * r * r + 288 * r * v + 64 * r**3
    eq = (k0 - 432 * z / d**3) ** 2 - n0 * m0**2
    avg = sp.factor((eq + eq.subs(r, -r)) / 2)
    val = sp.cancel(avg.subs(r**2, R2) * d**8 / 12)
    assert not val.has(r)
    p = sp.Poly(val.subs(u, u - sp.Rational(12, 7) * z), u, z)
    assert p.degree_list() == (6, 6)
    for i in range(7):
        for j in range(7):
            coeff = sum(
                p.coeff_monomial((a, b))
                * comb(i, a)
                * comb(j, b)
                / (6**a * 100**b * comb(6, a) * comb(6, b))
                for a in range(i + 1)
                for b in range(j + 1)
            )
            assert coeff == 0 if (i == 0 and j < 2) else coeff > 0
    assert 3 - 8 * sp.Rational(49, 360) > sp.Rational(19, 10)
    assert sp.Rational(7, 2) ** 3 / 21**2 < sp.Rational(1, 10)
    assert sp.Rational(6, 10) * 7 / (288 * sp.Rational(19, 10)) < sp.Rational(1, 100)
    assert sp.Rational(49, 360) + sp.Rational(12, 700) < sp.Rational(1, 6)
    print("Opposite tests on the fold: 47 positive Bernstein controls and two zeros")


if __name__ == "__main__":
    main()
