"""Leading losses four and six for uniform tail selection. Python -B."""

import sympy as sp

from vertical_lines32 import a, c, chart, l

s, z, u = sp.symbols("s z u")
h = c[9]
mu, t, b0, b1, b2, b3, b4, b5, kap, b6, b7, b8 = sp.symbols(
    "mu t b0 b1 b2 b3 b4 b5 kap b6 b7 b8"
)


def line(polys, n):
    # Upper-bound family includes raw lines, allowing extra lower variation.
    if n == 4:
        delta = {
            c[4]: c[4] + s,
            c[6]: c[6] + t * s,
            c[7]: c[7] + b0 * s,
            c[8]: c[8] + b1 * s - sp.Rational(3, 2) * s**2,
            c[10]: c[10] + b2 * s + kap * s**2,
            c[11]: c[11] + b3 * s + b4 * s**2,
            c[12]: c[12] + b5 * s + b6 * s**2 + sp.Rational(7, 2) * s**3,
            c[13]: c[13] + b7 * s + b8 * s**2,
        }
    else:
        delta = {
            c[6]: c[6] + s,
            c[7]: c[7] + t * s,
            c[8]: c[8] + b0 * s,
            c[10]: c[10] + mu * s,
            c[11]: c[11] + b1 * s,
            c[12]: c[12] + b2 * s - sp.Rational(3, 2) * s**2,
            c[13]: c[13] + b3 * s - 3 * t * s**2,
        }
    return [sp.Poly(p.xreplace(delta), a, l, s) for p in polys]


def head(polys, weights, degrees, eta=1):
    out = []
    for p, d in zip(polys, degrees):
        top = 0
        for (i, j, k), coef in p.terms():
            pow0 = sum(x * y for x, y in zip((i, j, k), weights))
            assert pow0 <= d, (pow0, d)
            if pow0 == d:
                top += coef * z**i * u**k * eta**j
        out.append(sp.expand(top))
    return out


def signs_on(p, L, H):
    num, den = sp.cancel(p).as_numer_denom()
    sign = 1
    for b in (num, den):
        Q = sp.Poly(b, z, domain=sp.QQ)
        assert Q.eval(L) * Q.eval(H) > 0
        assert Q.degree() == 0 or Q.count_roots(L, H) == 0
        sign *= sp.sign(Q.eval(L))
    return sign


def outer(polys, n):
    f, g, j = head(polys, (2, 1, n), (10, 12, 13))
    n2, n3 = (2, 3) if n == 4 else (1, 2)
    assert sp.degree(f, u) == n2 and sp.Poly(g, u).LC() == (-7 if n == 4 else 3)
    assert sp.degree(g, u) == n3
    res = sp.Poly(sp.resultant(f, g, u), z)
    assert res.degree() == (15 if n == 4 else 10)
    rem = res.exquo(sp.Poly(z**n3, z))
    assert rem.eval(0) != 0 and rem.gcd(rem.diff()).degree() == 0
    L1 = sp.Poly(sp.subresultants(f, g, u)[-2], u)
    assert L1.degree() == 1
    num, den = -L1.nth(0), L1.nth(1)
    assert rem.gcd(sp.Poly(den, z)).degree() == 0
    jac = sp.expand(f.diff(z) * g.diff(u) - g.diff(z) * f.diff(u))
    score = []
    for (lo, hi), m in rem.intervals(eps=sp.Rational(1, 10**10)):
        assert m == 1 and hi < 0
        score.append(
            tuple(int(signs_on(t.subs(u, num / den), lo, hi)) for t in [jac, j])
        )
    print("loss", n, "nonzero angular roots", rem.degree(), "real signs", score)
    assert score == (
        [(-1, -1), (1, -1), (-1, -1), (1, -1)]
        if n == 4
        else [(1, -1), (-1, -1), (-1, -1), (1, 1)]
    )


def raw_checks():
    # A line starting at loss n with leading increment 4s.
    # Recover c_i(s)=c_i+sum_{j>=1} s^j C_ij by expanding at the base c.
    # Only the quadratic and cubic corrections matter for n=4,6.
    X, Y, R = sp.symbols("X Y R")
    for loss in (4, 6):
        higher = 4 * X**loss + 4 * R * X ** (loss + 1) + 4 * Y * X ** (loss + 2)
        q2 = sp.binomial(sp.Rational(1, 4), 2) * sp.expand(
            higher**2 * (1 - 7 * c[2] * X**2)
        )
        # For loss 4 the coefficient at 5 vanishes.
        if loss == 4:
            q2 = q2.subs(R, 0).expand()
            assert q2.coeff(X, 8) == -sp.Rational(3, 2) and q2.coeff(X, 9) == 0
            assert q2.coeff(X, 10) == -3 * Y + sp.Rational(21, 2) * c[2]
            assert 4**3 * sp.binomial(sp.Rational(1, 4), 3) == sp.Rational(7, 2)
        else:
            q2 = q2.expand()
            assert q2.coeff(X, 12) == -sp.Rational(3, 2) and q2.coeff(X, 13) == -3 * R
    assert 3 * sp.Rational(7, 8) + sp.Rational(1, 4) - 3 == -sp.Rational(1, 8)
    print("Raw-line quadratic, cubic and loss-two corrections verified.")


def check():
    raw_checks()
    forms = chart()
    p4, p6 = line(forms, 4), line(forms, 6)
    outer(p4, 4)
    outer(p6, 6)
    assert head(p4, (-4, 1, 2), (4, 6, 7)) == [
        4 * z - 2 * kap * u**2,
        12 * z - 7 * u**3,
        16 * z,
    ]
    assert head(p6, (-6, 1, 2), (2, 4, 5)) == [
        4 * z - 2 * mu * u,
        12 * z + 3 * u**2,
        16 * z,
    ]
    assert head(p6, (-7, 1, 1), (1, 3, 4)) == [
        4 * z - 2 * h - 2 * mu * u,
        12 * z - 2 * h,
        16 * z - 6 * h,
    ]
    zero = [sp.Poly(p.as_expr().subs(mu, 0), a, l, s) for p in p6]
    for sign in (1, -1):
        vals = [v.subs(z, sign * z) for v in head(p4, (-14, 2, 1), (2, 6, 8), sign)]
        assert vals == [
            sign * (4 * z - 2 * h) - 2 * kap * u**2,
            sign * (12 * z - 2 * h),
            16 * z - 6 * h,
        ]
        vals = [v.subs(z, sign * z) for v in head(zero, (-14, 2, 3), (2, 6, 8), sign)]
        assert vals == [
            sign * (4 * z - 2 * h),
            sign * (12 * z - 2 * h) + 3 * u**2,
            16 * z - 6 * h,
        ]
    print("All inner scales and both l signs verified.")


if __name__ == "__main__":
    check()
