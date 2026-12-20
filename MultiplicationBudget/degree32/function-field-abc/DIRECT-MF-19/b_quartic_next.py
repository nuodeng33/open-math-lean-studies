"""The quartic model with a second-degree target in the third residue class."""

import sympy as sp

from b_quartic import A, B, C, d, e, pure, r, t, x, y, z

if not __debug__:
    raise RuntimeError("Enable assertions.")

q, u, m = sp.symbols("q u m")


def positive(f):
    """Certify strict positivity on d>=27/10, z>=1, -1/10<=x<=0."""
    p = sp.Poly(f, d, z, x, domain=sp.ZZ)
    n = p.degree(x)
    clean = sp.cancel((1 + x) ** n * f.subs(x, -x / (10 + 10 * x)))
    check = sp.Poly(clean.subs({d: d + sp.Rational(27, 10), z: z + 1}), d, z, x)
    assert all(v > 0 for v in check.coeffs())
    assert check.coeff_monomial((0, 0, 0)) > 0
    assert check.coeff_monomial((0, 0, n)) > 0
    return len(check.terms())


def branch(U, tr):
    sub = {A: 1, B: -x, C: y, r: z + 1}
    F = sp.expand(U.subs(sub))
    assert sp.expand(F.coeff(t, 3).diff(e) - d - z) == 0
    E = (d**3 + d**2 - d * z + d - z) / (d + z)
    F = sp.Poly(sp.cancel(F.subs(e, E)), t)
    f = (d + z) * x**2 + (d + 4) * z * x + z + (d + 2) * z * y
    g = (
        -(d * x + d * z + 2 * x * z - 2 * x + 4 * z) * y
        + x**3
        - 3 * x**2 * z
        + 3 * x**2
        - 4 * x * z
        + x
        - z
    )
    p0, m0 = 2 * z - d, d * (z - 1) - 1
    s = (d + 2) * ((z + 1) * (x + 1) + y) - d - 1
    assert all(
        sp.expand(F.nth(i) - v) == 0 for i, v in enumerate([g, f, -s, 0, m0, p0, 3])
    )
    Y = -f.subs(y, 0) / ((d + 2) * z)
    G = sp.cancel((d + 2) * z * g.subs(y, Y))
    S = sp.cancel(s.subs(y, Y))
    assert (
        sp.expand(z * S - ((d + 2) * z**2 * (1 + x) - 2 * x * z - (d + z) * x**2)) == 0
    )
    assert sp.expand(G.subs(x, 0) - 2 * z**2) == 0
    lin = tr.subs(sub).subs({e: E, y: Y})
    J = sp.cancel(lin * (d + z) * (d + 2) ** 2 * z**2 / 16)
    rows = [
        [a.diff(i) for i in (d, z, x)] + [n * a]
        for a, n in ((G, 0), (m0, 2), (p0, 1), (S, 4))
    ]
    K = sp.cancel(z**2 * sp.Matrix(rows).det(method="domain-ge"))
    polys = [-1000 * G.subs(x, -sp.Rational(1, 10)), G.diff(x), sp.expand(z * S), J, K]
    print("Positive polynomials, term counts:", [positive(v) for v in polys])


def obstruction_b(U):
    # d=1, p=w=0. q can be zero.
    F = sp.Poly(sp.expand(U.subs({d: 1, A: q - sp.Rational(1, 2), r: q})), t)
    assert F.nth(5) == 0
    assert sp.expand(F.nth(4) - sp.Rational(3, 4) + q**2) == 0
    E = sp.Rational(7, 12) + q**2 / 3
    assert sp.cancel(F.nth(3).subs(e, E)) == 0 and F.nth(3).diff(e) == sp.Rational(3, 2)
    F2 = sp.expand(F.nth(2).subs(e, E))
    assert F2.subs(q, 0) == -sp.Rational(1, 16)
    assert F2.diff(C) == -2 * q
    C0 = sp.cancel((F2.subs(C, 0) - u) / (2 * q))
    g, f = [sp.cancel(F.nth(i).subs({e: E, C: C0})) for i in (0, 1)]
    R = sp.Poly(sp.cancel(-(2**17) * q**2 * sp.resultant(g, f, B)), u)
    a, b, c, v = R.all_coeffs()
    assert sp.expand(a - 4096 * (4 * q - 9) ** 2) == 0
    assert sp.expand(b.subs(q, sp.Rational(1, 2))) == 0
    for h, n in [(v, 4), (4 * a * c - b**2, 2)]:
        h = sp.exquo(h, (2 * q - 1) ** n, q)
        assert h.subs(q, 0) > 0
        assert sp.count_roots(h, -sp.Rational(87, 100), sp.Rational(87, 100)) == 0
    print("B obstruction checked.")


def obstruction_c():
    a, b, c, j, k, l, n, H = sp.symbols("a b c j k l n H")
    D = t**2 + d * t + e
    M = t**3 + a * t**2 + b * t + c
    N = q * t**2 + n * t
    V = k * t + l
    F = sp.Poly(sp.expand(D * (M**2 - N**2 + j * D + V) + H * M), t)
    U = sp.Poly(
        sp.expand(
            M**2 - N**2 + 2 * j * D + V - 2 * q * N * D + (t + r) * (2 * M * D + H)
        ),
        t,
    )
    vals = {}
    for i, v in zip(range(7, 1, -1), [a, b, c, j, k, l]):
        row = sp.expand(F.nth(i).subs(vals))
        assert row.diff(v) == (2 if i >= 5 else 1)
        vals[v] = -row.subs(v, 0) / row.diff(v)
    assert sp.expand(U.nth(5).subs(vals) - 2 * r) == 0
    vals[r] = 0
    rows = [sp.expand(U.nth(i).subs(vals)) for i in range(5)]
    assert sp.expand(rows[4] - 3 * d**2 / 4 + q**2) == 0
    assert sp.expand(rows[3] - d * (12 * e - 7 * d**2 - 4 * q**2) / 8) == 0
    rest = rows[1] - d * (rows[2] - u)
    rest = sp.expand(rest.subs(e, (7 * d**2 + 4 * q**2) / 12)).subs(
        q**2, 3 * d**2 / 4 - m
    )
    assert (
        sp.expand(rest - d * (19 * d**4 - 20 * m * d**2 + 4 * m**2 + 12 * u) / 12) == 0
    )
    print("C obstruction checked.")


if __name__ == "__main__":
    U, tr = pure()
    branch(U, tr)
    obstruction_b(U)
    obstruction_c()
