"""Sharp regular threshold for the quartic flag at w=0. No numerical tests."""

import b_quartic as b
import c_quartic as c
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")

Z = s.Rational
lo, hi = Z(406, 1000), Z(407, 1000)
lower, upper = Z(559669, 1375280), Z(407328, 1000931)


def positive(expr, *gen):
    p = s.Poly(expr, *gen)
    assert p.TC() > 0 and min(p.coeffs()) > 0


def c_limit():
    d, m = c.d, c.m
    sub = {c.w: 0, c.p: 1}
    f = c.F.subs(sub)
    m0 = d * (3 * d + 2) / 4
    assert s.expand(c.q2.subs(sub) - m0 + m) == 0
    assert s.expand(f.subs(m, m0) + d**4 * (25 * d**2 + 8 * d - 1) / 4) == 0
    assert s.expand(f.diff(m).subs(m, m0) - 2 * d**2 * (d - 1) * (7 * d + 3)) == 0
    assert s.expand(f.diff(m, 2) - 8 * (1 - d**2)) == 0
    x, u = s.symbols("x u")
    positive(-f.subs({d: -Z(4, 5) - x, m: Z(1, 8)}), x)
    assert (
        s.expand(
            c.F.subs({c.p: 0, c.w: 0}) - d**2 * (-19 * d**4 + 20 * d**2 * m - 4 * m**2)
        )
        == 0
    )
    # On d>=.6, 1/8<=m<=.407 the sextic is strictly concave.
    ext = {d: Z(3, 5) + x, m: hi - u}
    positive(-f.diff(d, 2).subs(ext), x, u)
    positive(c.S.subs(sub).subs(ext), x, u)
    assert f.subs(d, 1) == -8
    assert f.diff(d).subs({d: Z(3, 5), m: hi}) > 0
    positive(-f.diff(d, m).subs({d: Z(3, 5), m: Z(1, 8) + u}), u)
    positive(-f.diff(d).subs({d: 1, m: hi - u}), u)
    assert f.subs({d: Z(5, 8), m: lo}) > 0
    assert m0.subs(d, Z(3, 5)) > hi
    assert s.Poly(f.subs(m, hi), d).count_roots(Z(9, 20), 1) == 0
    assert m0.subs(d, Z(9, 20)) < hi
    r = s.Poly(
        s.cancel(s.resultant(f, f.diff(d), d) / (1245184 * m**4)), m, domain=s.ZZ
    )
    assert r.degree() == 10 and r.LC() == 175104 and r.TC() == -149
    assert r.count_roots(Z(1, 8), Z(5, 4)) == r.count_roots(lower, upper) == 1
    assert lo < lower < upper < hi and r.eval(lower) * r.eval(upper) < 0
    assert r.gcd(r.diff()).degree() == 0
    # At least one of the n roots has invertible transverse blocks.
    assert c.safe(1, (Z(1, 8), hi), (0, 0), (Z(3, 5), 1))
    print(
        "C: one transition in",
        (lower, upper),
        ", ordinary fold, transverse check passed.",
    )


def extreme(R, p, M):
    d, z = b.d, b.z
    assert s.degree(R, z) == 6
    top = sum(a * d**i * z**j for (i, j), a in s.Poly(R, d, z).terms() if i + j >= 11)
    assert s.expand(top - d**5 * z**4 * (d**2 + 4 * d * z + 2 * z**2)) == 0
    # R=0 and p=0 imply 0<=d<1.
    cut = s.Poly(R.subs(z, d / 2), d)
    assert cut.count_roots(-s.oo, 0) == 1 and cut.eval(0) == 0
    assert cut.count_roots(1, s.oo) == 0
    assert s.factor(R.subs(d, -2)) == 4 * (z - 2) ** 3
    J = s.expand(
        R.diff(z) * (M.diff(d) * p + 2 * M) - R.diff(d) * (M.diff(z) * p - 4 * M)
    )
    assert s.degree(J, z) == 7
    P = s.Poly(s.resultant(R, J, z), d).sqf_part()
    P = P.exquo(s.Poly(d * (d + 2), d))
    assert P.degree() == 54
    # For any common finite root, a*z+c0=0, even if leading terms drop.
    L = s.Matrix(
        [
            [s.expand(k * z**j).coeff(z, i) for i in range(11, -1, -1)]
            for k, n in ((R, 6), (J, 5))
            for j in range(n)
        ]
    )
    a, c0 = [L[:, list(range(10)) + [j]].det(method="domain-ge") for j in (10, 11)]
    assert s.gcd(P, s.Poly(a, d)).degree() == 0
    target = s.Poly(405 * p**2 - 1000 * M, z)
    assert target.degree() == 2
    test = s.Poly(
        sum(target.nth(i) * (-c0) ** i * a ** (2 - i) for i in range(3)), d, domain=s.ZZ
    )
    ints = P.intervals(eps=Z(1, 10**105))
    assert len(ints) == 14
    coeffs = test.all_coeffs()
    for (left, right), mult in ints:
        assert mult == 1
        low = high = 0
        for coeff in coeffs:
            terms = [r * x + coeff for r in (left, right) for x in (low, high)]
            low, high = min(terms), max(terms)
        assert low > 0
    print("B: all 14 real critical candidates strictly below 81/200.")


def b_limit():
    t, A, B, C, d, e, r, x, y, z = b.t, b.A, b.B, b.C, b.d, b.e, b.r, b.x, b.y, b.z
    U, tr = b.pure()
    p = s.Symbol("p")
    rows = [s.expand(U.coeff(t, i).subs({A: 0, r: (d + p) / 2})) for i in range(7)]
    assert rows[6] == 3 and rows[5] == p and s.expand(2 * rows[4] - d * (d + p)) == 0
    assert s.expand(rows[3] * 2 - (3 * d + p) * e + 2 * d**3) == 0
    assert s.expand(rows[2] * 2 - d * (B * (d + p) - 2 * C)) == 0
    sub = {e: 2 * d**3 / (3 * d + p), C: B * (d + p) / 2}
    assert (
        s.cancel(4 * rows[1].subs(sub) - B * (2 * B * (3 * d + p) + d * (d + p) ** 2))
        == 0
    )
    assert s.cancel(2 * rows[0].subs(sub) - B**2 * ((2 * d + p) * (d + p) - 2 * B)) == 0
    assert (
        s.expand(
            (2 * d + p) * (3 * d + p) + d * (d + p) - (7 * d**2 + 6 * d * p + p**2)
        )
        == 0
    )
    assert tr.subs({A: 0, B: 0, C: 0}) == 0

    # A nonzero: scale by A, including negative A.
    u = s.expand(U.subs({A: 1, B: -x, C: y, r: z + 1}))
    p, M = 2 * z - d, d * (z - 1) - 1
    assert u.coeff(t, 5) == p and s.expand(u.coeff(t, 4) - M) == 0
    assert u.coeff(t, 2).diff(e) == d + z
    e0 = -u.coeff(t, 2).subs(e, 0) / (d + z)
    g, f, w = [s.cancel(u.coeff(t, i).subs(e, e0)) for i in (0, 1, 3)]
    assert s.expand(w - (d + 2) * ((z + 1) * (x + 1) + y) + d + 1) == 0
    y0 = -(z + 1) * x - z - 1 / (d + 2)
    assert s.cancel(w.subs(y, y0)) == 0
    ff, gg = [s.cancel(i.subs(y, y0)) for i in (f, g)]
    R = s.cancel(-s.resultant(ff, gg, x) * (d + 2) ** 2 / z**2)
    assert s.Poly(R, d, z, domain=s.ZZ)
    extreme(R, p, M)


if __name__ == "__main__":
    c_limit()
    b_limit()
