"""Regular B roots of the quartic model for m<0, w=0 and u nonzero."""

from fractions import Fraction as Q
from math import prod

import sympy as sp
from flint import fmpz_mpoly_ctx

from b_quartic import A, B, C, d, e, pure, r, t

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

p, q, u = sp.symbols("p q u")
R = sp.Rational


def equations():
    U, T = pure()
    sub = {A: q - d / 2, r: q + p / 2}
    rows = sp.Poly(U.subs(sub), t)
    assert rows.nth(6) == 3 and rows.nth(5) == p
    assert sp.expand(rows.nth(4) - (3 * d**2 + 2 * d * p) / 4 + q**2) == 0
    assert rows.nth(3).diff(e) == (3 * d + p) / 2
    E = sp.cancel(-2 * rows.nth(3).subs(e, 0) / (3 * d + p))
    P2 = sp.cancel(rows.nth(2).subs(e, E))
    assert P2.diff(C) == -2 * q
    assert sp.cancel(P2.subs(q, 0) + d**4 / 16) == 0
    assert rows.nth(2).subs({q: 0, p: 0, d: 0}) == 0
    CC = sp.cancel((P2.subs(C, 0) - u) / (2 * q))
    f, g = [sp.cancel(rows.nth(i).subs({e: E, C: CC})) for i in (1, 0)]
    return f, g, T.subs(sub), E, CC


def rp(f):
    return sp.Poly(f, q, u, domain=sp.QQ)


def resultant_q(f, g):
    ctx = fmpz_mpoly_ctx.get(("q", "u"))

    def pol(a):
        return ctx.from_dict({m: int(v) for m, v in rp(a).clear_denoms()[1].terms()})

    res = pol(f).resultant(pol(g), 0)
    assert all(i == 0 for i, j in res.monoms())
    return sp.Poly.from_dict(
        {(int(j),): int(v) for (_, j), v in res.terms()}, u
    ).primitive()[1]


def factors(expr):
    return {
        sp.Poly(f, u, domain=sp.QQ).monic(): k for f, k in sp.factor_list(expr, u)[1]
    }


def regular_axis(f, g, T, E, CC):
    # The shape coordinate is q in units of the old d.
    sub = {d: 1, p: 0, u: u * (q**2 - R(3, 4)) ** 2}
    F = sp.expand(8 * f.subs(sub))
    G = sp.cancel(128 * q * g.subs(sub))
    H = sp.cancel(q**2 * T.subs({p: 0, d: 1}).subs({e: E.subs(sub), C: CC.subs(sub)}))
    assert F.coeff(B, 2) == 12
    rem = sp.rem(G, F, B)
    a, b = sp.expand(rem).coeff(B), sp.expand(rem).coeff(B, 0)
    assert sp.expand(rem - a * B - b) == 0
    res = sp.expand(sp.resultant(F, G, B) / 64)
    co = sp.Poly(res, q)
    assert co.degree() == 14 and sp.factor(co.LC()) == -16384 * u**2 * (4 * u + 1)
    assert sp.expand(sp.rem(res, q**2 - R(3, 4), q) - 128 * (532 * q - 465)) == 0
    hs = sp.Poly(H, B).all_coeffs()
    test = sum(
        (rp(h) * (-rp(b)) ** (len(hs) - i - 1) * rp(a) ** i for i, h in enumerate(hs)),
        rp(0),
    ).as_expr()
    print("Axis eliminants", len(hs), rp(test).degree_list(), flush=True)
    disc = factors(sp.discriminant(res, q))
    bad = factors(resultant_q(res, test * a))
    print("disc", [(k.degree(), j) for k, j in disc.items()], flush=True)
    print("guard", [(k.degree(), j) for k, j in bad.items()], flush=True)

    def monic(h):
        return sp.Poly(h, u, domain=sp.QQ).monic()

    def bydegree(polys, n):
        [v] = [h for h in polys if h.degree() == n]
        return v

    r7 = bydegree(disc, 7)
    r23 = bydegree(disc, 23)
    r22 = bydegree(bad, 22)
    assert disc == {
        monic(u): 7,
        monic(9 * u + 1): 2,
        monic(27 * u + 1): 1,
        r7: 2,
        r23: 1,
    }
    assert set(bad) == {
        monic(u),
        monic(4 * u + 1),
        monic(9 * u + 1),
        monic(27 * u + 1),
        r7,
        r22,
    }
    assert bad[r22] == 1

    def real(h):
        return h.count_roots(-sp.oo, sp.oo)

    assert real(r7) == r7.count_roots(-R(23, 100), -R(22, 100)) == 1
    assert real(r23) == r23.count_roots(-R(36, 1000), -R(35, 1000)) == 1

    def allowed(poly):
        h = sp.Poly(poly, q)
        assert not h.count_roots(R(86, 100), R(87, 100))
        assert not h.count_roots(-R(87, 100), -R(86, 100))
        return h.count_roots(-sp.oo, -R(87, 100)) + h.count_roots(R(87, 100), sp.oo)

    for val in (-1, -R(24, 100), -R(1, 5), -R(1, 15), -R(36, 1000), -R(1, 100), 1):
        assert allowed(res.subs(u, val)) == 2
    for val in (-R(1, 4), -R(1, 9), -R(1, 27), 0):
        h = sp.Poly(res.subs(u, val), q)
        obstacle = sp.Poly((test * a * res.diff(q)).subs(u, val), q)
        sq = h.sqf_part()
        simple = sq.exquo(sq.gcd(obstacle))
        assert allowed(simple) >= 1
    print("Regular axis intervals and rational exceptions", flush=True)

    # The degree-seven exception has two B roots over one q.
    h7 = (
        256 * q**7
        - 4032 * q**6
        + 2112 * q**5
        - 6480 * q**4
        + 5616 * q**3
        - 5076 * q**2
        + 1708 * q
        - 279
    )
    assert sp.count_roots(h7, 15, 16) == 1
    U = sp.cancel(-a.subs(u, 0) / a.diff(u))
    assert sp.cancel(a.subs(u, U)) == 0
    M = sp.Poly(h7, q, domain=sp.QQ)
    num, den = (sp.Poly(v, q, domain=sp.QQ) for v in sp.fraction(U))
    ubar = num.rem(M) * den.invert(M)

    def at(poly):
        value = sp.Poly(0, q, domain=sp.QQ)
        for coeff in sp.Poly(poly, u).all_coeffs():
            value = (value * ubar + sp.Poly(coeff, q, domain=sp.QQ)).rem(M)
        return value.as_expr()

    assert at(b) == at(r7.as_expr()) == 0
    disc_B = sp.cancel(sp.discriminant(F, B).subs(u, U))
    assert disc_B.subs(q, 15) > 0
    assert all(sp.count_roots(h, 15, 16) == 0 for h in sp.fraction(disc_B))
    jac = sp.expand(F.diff(q) * G.diff(B) - F.diff(B) * G.diff(q))
    for guard in (jac, H):
        v = at(sp.resultant(F, guard, B))
        assert sp.degree(sp.gcd(v, h7), q) == 0
    print("Two regular roots at the degree-seven exception", flush=True)


class I:
    """Closed rational intervals, for two isolated algebraic parameters."""

    def __init__(self, a, b=None):
        self.lo, self.hi = Q(a), Q(a if b is None else b)
        assert self.lo <= self.hi

    @staticmethod
    def cast(b):
        return b if isinstance(b, I) else I(b)

    def __add__(self, h):
        h = self.cast(h)
        return I(self.lo + h.lo, self.hi + h.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, h):
        return self + (-h)

    def __rsub__(self, h):
        return -self + h

    def __mul__(self, h):
        h = self.cast(h)
        pts = [a * b for a in (self.lo, self.hi) for b in (h.lo, h.hi)]
        return I(min(pts), max(pts))

    __rmul__ = __mul__

    def __truediv__(self, h):
        h = self.cast(h)
        assert h.sign()
        return self * I(1 / h.hi, 1 / h.lo)

    def __pow__(self, k):
        assert k >= 0
        out = I(1)
        for _ in range(k):
            out = out * self
        return out

    def sign(self):
        return int(self.lo > 0) - int(self.hi < 0)


def value(poly, data):
    a = sp.Poly(poly, *data, domain=sp.QQ)
    return sum(
        (
            Q(c) * prod(x ** int(k) for x, k in zip(data.values(), m))
            for m, c in a.terms()
        ),
        I(0),
    )


def isolated(f, g, T, E, CC, root, coord, polynomial):
    # v parametrizes the conic through (d,q)=(-1,h).
    v, h = sp.symbols("v h")
    dd = (1 + 4 * v**2 + 8 * v * h) / (3 - 4 * v**2)
    qq = (h * (3 + 4 * v**2) + 4 * v) / (3 - 4 * v**2)
    assert sp.cancel((3 * dd**2 + 2 * dd) / 4 - qq**2 - R(1, 4) + h**2) == 0
    h0 = I(Q(root, 10**36), Q(root + 1, 10**36))
    assert (
        polynomial.subs(q, R(h0.lo.numerator, h0.lo.denominator))
        * polynomial.subs(q, R(h0.hi.numerator, h0.hi.denominator))
        < 0
    )
    v0 = I(Q(coord, 10**19), Q(coord + 1, 10**19))
    F = sp.cancel(8 * f.subs(p, 1))
    G = sp.cancel(128 * q * g.subs(p, 1))

    def evaluate(v, full=False):
        den = 3 - 4 * v**2
        D = (1 + 4 * v**2 + 8 * v * h0) / den
        Q0 = (h0 * (3 + 4 * v**2) + 4 * v) / den
        J = -((1 + 2 * h0) ** 4) / (16 * (1 + h0))
        assert (3 * D + 1).sign() and Q0.sign()
        pt = {d: D, q: Q0, u: J}
        a, b, c = (value(k, pt) for k in sp.Poly(F, B).all_coeffs())
        l, h, j, k = (value(w, pt) for w in sp.Poly(G, B).all_coeffs())
        assert a.sign()
        u1 = a * a * j - a * c * l - a * b * h + b * b * l
        v1 = a * a * k - a * c * h + b * c * l
        U = -v1 / u1
        if full:
            pt[B] = U
            jac = 8 * q * (F.diff(d) * G.diff(B) - F.diff(B) * G.diff(d)) + (
                6 * d + 2
            ) * (F.diff(q) * G.diff(B) - F.diff(B) * G.diff(q))
            assert value(jac, pt).sign()

            def rational(w):
                num, div = sp.fraction(sp.cancel(w.subs(p, 1)))
                return value(num, pt) / value(div, pt)

            assert value(T.subs(p, 1), {**pt, e: rational(E), C: rational(CC)}).sign()
        return (a * U**2 + b * U + c).sign()

    assert evaluate(I(v0.lo)) * evaluate(I(v0.hi)) == -1
    evaluate(v0, True)


def nonzero_p(f, g, T, E, CC):
    sub = {d: -1, p: 1, B: 0}
    E0 = E.subs(sub)
    C0 = CC.subs(sub)
    assert sp.expand(E0 - R(3, 4) - q**2) == 0
    assert sp.cancel(C0 + (16 * u + (1 + 2 * q) ** 4) / (32 * q)) == 0
    assert all(
        sp.cancel(h.subs(sub)) == 0 for h in (f, g, f.diff(B), f.diff(d) + u / 2)
    )
    G = sp.cancel(16 * q * g.diff(B).subs(sub))
    assert sp.expand(G - (16 * u * (1 + q) + (1 + 2 * q) ** 4)) == 0
    det = sp.cancel(T.subs(sub).subs({e: E0, C: C0}))
    H = sp.Poly(
        sp.cancel(-128 * q * det / (1 + 2 * q) ** 2), q, u, domain=sp.ZZ
    ).as_expr()

    def exclude(a, b):
        return sp.Poly(sp.resultant(a, b.subs(q, -q), u), q).primitive()[1].monic()

    hh = exclude(H, H)
    assert hh.count_roots(-sp.oo, sp.oo) == 1 and hh(0) == 0
    gg = 16 * q**4 - 8 * q**2 - 7
    hg = (
        8192 * q**9
        - 7424 * q**8
        - 22784 * q**7
        + 52352 * q**6
        - 57408 * q**5
        + 44032 * q**4
        - 25136 * q**3
        + 9720 * q**2
        - 1836 * q
        + 301
    )
    assert exclude(G, G) == sp.Poly(q * gg, q).monic()
    assert exclude(H, G) == sp.Poly(q * hg, q).monic()
    assert sp.count_roots(gg, 0, sp.oo) == 1 and sp.count_roots(hg, -sp.oo, sp.oo) == 1
    isolated(
        f, g, T, E, CC, 978318343478515956422104436385022215, 18924165214524273395, gg
    )
    isolated(
        f,
        g,
        T,
        E,
        CC,
        2309415053294958701858803905224881559,
        27382116502172864268,
        hg.subs(q, -q),
    )
    assert sp.expand(det.subs(q, R(1, 2)) + 16 * (1 - 2 * u) * (1 + u)) == 0
    assert sp.expand(G.subs(q, R(1, 2)) - 24 * u - 16) == 0
    print("Nonzero p and both exceptional parameters checked.", flush=True)


def singular(f, g, T, E, CC):
    # The exceptional normalized point p=1,m=0,u=1/2 has no invertible transverse matrix.
    sub = {p: 1, u: R(1, 2)}
    poly = sp.Poly(
        sp.resultant(sp.cancel(8 * f.subs(sub)), sp.cancel(128 * q * g.subs(sub)), B),
        d,
        q,
    )
    assert poly.total_degree() == 17
    form = sum(
        c * 2**i * (2 * t) ** j * (4 * t * t - 3) ** (17 - i - j)
        for (i, j), c in poly.terms()
    )
    rest = sp.exquo(form, 4 * t * t - 1, t)
    assert sp.degree(rest, t) == 32 and sp.count_roots(rest, -sp.oo, sp.oo) == 0
    assert sp.expand(f.subs({**sub, d: -1}) + B**2) == 0
    for sign in (-1, 1):
        spec = {**sub, d: -1, q: R(sign, 2), B: 0}
        assert g.subs(spec) == 0
        assert sp.cancel(T.subs(spec).subs({C: CC.subs(spec), e: E.subs(spec)})) == 0

    import c_quartic as c4

    R0 = c4.F.subs({c4.m: 0, c4.w: 0})
    R1 = sp.expand(R0 - 4 * d * (3 * d + p) * u)
    assert R1.subs(p, 0) == -19 * d**6 - 12 * d**2 * u
    residual = sp.exquo(R1.subs(sub), -d, d)
    assert all(residual.subs(d, value) != 0 for value in (-R(2, 3), 0))
    assert (
        sp.count_roots(residual, -sp.oo, sp.oo)
        == sp.count_roots(residual, -R(2, 3), 0)
        == 1
    )
    low = [sp.expand(f.subs({d: 0, q: 0})) for f in c4.u1[:4]]
    n, b = c4.n, c4.b
    assert low == [
        b * p / 2 - e**3 / 4 + e * n**2,
        -(e**2) * p / 2,
        3 * e**2 / 4 + n**2,
        e * p / 2,
    ]
    assert c4.lin[0, :].subs({d: 0, q: 0, e: 0, b: 0}) == sp.zeros(1, 7)
    print("Two exceptional directions at m=0 checked.")


if __name__ == "__main__":
    model = equations()
    regular_axis(*model)
    nonzero_p(*model)
    singular(*model)
