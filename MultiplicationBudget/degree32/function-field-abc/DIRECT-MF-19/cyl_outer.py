"""Checks for CYL-OUTER.md. Python 3.11+, SymPy, python-flint, Git."""

import sympy as sp
from radial_six import center, upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

Q = sp.Rational
p, v, C = sp.symbols("p v C")
lo, hi = Q(39184, 10000), Q(39185, 10000)


def positive(f, x, left=0, right=sp.oo):
    """Strict root-free sign on a nonnegative interval, disregarding zero poles."""
    f = sp.cancel(f)
    num, den = (sp.Poly(g, x) for g in sp.fraction(f))
    assert num.count_roots(left, right) == 0
    if left == 0 and den.eval(0) == 0:
        den = den.exquo(sp.Poly(x ** min(j[0] for j in den.monoms()), x))
    assert den.count_roots(left, right) == 0
    assert num.eval(left) * den.eval(left) > 0


def controls(idx):
    data = {idx.names[i]: Q(str(q)) for i, q in center().items()}
    S = idx.names[7:22]
    H = sp.Symbol("H")
    y, z, x = (idx.names[j] / idx.names[34] for j in (33, 32, 30))
    xi = x - Q(3, 4) * (S[14] * z + S[13] * y - S[14] ** 2) - S[12]
    u = idx.x
    f, g = sp.expand(64 * idx.F), sp.expand(256 * idx.G)
    L = sp.expand((g - S[14] * u * f) / u**5 + 2 * f / u**3).coeff(u, 0)
    rem = sp.expand(L - 512 * H * xi)
    assert rem.free_symbols <= {H, *S[3:]}
    sub = data | {H: -1}
    assert rem.subs(sub) == Q(271964, 128)
    assert sp.expand(f.subs(sub)).coeff(u, 4) == Q(771, 128) - 128 * z
    assert sp.expand(f.subs(sub)).coeff(u, 2) == -768 - 128 * y
    b = (S[13] - H / p) / 4
    a = (S[14] - p) / 4
    flag = {idx.names[6]: a, idx.names[5]: b}
    tau = idx.names[34]

    def at(obj):
        return sp.cancel(idx.gg.symbols(obj).subs(flag).subs(sub))

    base = at(idx.Ber)
    r = sp.cancel(at(idx.Mer) / base)
    B = sp.Poly(sp.cancel(p**3 * base), p)
    D = sp.Poly(sp.cancel(p**4 * base.diff(p)), p)
    assert B.degree() == D.degree() == 6
    assert B.LC() < 0 and B.count_roots(-sp.oo, sp.oo) == 0
    assert D.count_roots(-sp.oo, sp.oo) == 2 and D.count_roots(0, sp.oo) == 1
    assert D.eval(lo) > 0 > D.eval(hi)
    assert sp.Poly(sp.cancel(r * B.as_expr()), p).degree() == 8
    positive(p * r.diff(p) - r - 4, p)
    offset = -512 * r + 6 * 128 / p + p * Q(771, 128) - Q(271964, 128)
    positive(-137 - offset, p, lo, hi)
    assert offset.subs(p, 2) < 271
    assert 1 / hi > Q(255, 1000) and 1 / lo < Q(256, 1000)
    print("B, D, r and both scalar bounds checked.")

    # Use lambda = ell/K for the cut polynomials. Extract at generic S.
    K, ell = idx.names[0], idx.names[3]
    lam = sp.Symbol("lam")
    data0 = {S[11]: 3 * (S[13] * S[14] - H) / 4}

    def row(i):
        h = idx.gg.symbols(idx.gg.eqs[i]).subs(flag | {ell: K * lam}).subs(data0)
        return sp.Poly(sp.expand(h / K**3), lam).all_coeffs()

    c2, _, _ = row(2)
    w, v2, g1, _ = row(3)
    B0 = sp.expand(idx.gg.symbols(idx.Ber).subs(flag).subs(data0))
    assert not sp.expand(c2 - 2 * p * B0.diff(p)) and w == 2 * H
    assert v2.free_symbols <= {p, H, *S[3:]}
    # After the substitution K=-tau/B0 in the 1/K coefficient, g1
    # depends affinely on z, y, and positively scaled K.
    k0, k1, k2 = sp.Poly(sp.expand(g1 * K), K).all_coeffs()
    assert k0 == 3 * H / 2 and k1.free_symbols <= {p, H, *S[3:]}
    rem = sp.expand(k2 - p * idx.names[32] - H * idx.names[33] / p)
    assert sp.cancel(rem / tau).free_symbols <= {p, H, *S[3:]}
    gb = k1.subs(sub) - base * (sp.expand(rem / tau).subs(sub) + Q(31, 10) * p + 2 / p)
    positive(-gb - v2.subs(sub) ** 2 / 6 - Q(3, 5), p, 2, 4)
    print("The derivative of the cut cubic is strictly negative in the required box.")


def inequalities():
    a = 25 * v**2 + 120 * v + C / v**2 - 100 / v**4
    t = 55 * v**3 + 200 * v**2 + Q(1285, 128) * v + (6 * C + 1280) / v - 380 / v**3
    b = t - Q(392, 100) * a - Q(255, 1000) * C + 136
    b2 = t - Q(2001, 1000) * a - Q(499, 1000) * C - 272
    for amin, cmin, pivot, test in [
        (390, -769, Q(53, 20), b),
        (313, -513, Q(463, 200), b),
        (313, -769, Q(121, 50), b2),
    ]:
        z = Q(9, 5)
        assert a.subs({C: 0, v: z}) < amin
        lower = v**2 * (amin - a.subs(C, 0))
        positive(test.subs(C, 0), v, z)
        positive(test.subs(C, lower), v, z, pivot)
        positive(test.subs(C, cmin), v, pivot)
    print("All three affine endpoint tests with C negative checked.")

    b = t - Q(392, 100) * a - Q(256, 1000) * C + 136
    positive(b.subs(C, 0), v)
    positive(b.diff(C), v, Q(7, 10), 22)
    upper = (100 / v**2 + 334 * v**2) / (1 - v**2 / 4)
    positive(b.subs(C, upper), v, 0, Q(7, 10))
    positive(b.subs(C, 100 * v**3), v, 22)
    assert 25 * 4 + 120 * 2 * Q(1001, 1000) - Q(100, 16) < 334
    assert Q(25, 2200) + Q(122, 48400) + Q(1, 484) < Q(17, 1000)
    assert Q(98, 25) * Q(17, 1000) + Q(256, 1000) < Q(1, 3)
    assert Q(1, 2) * (55 * 4 - 205) * 22 > Q(1300, 22)
    print("Positive C, small root and far end checked.")


if __name__ == "__main__":
    inequalities()
    controls(upstream())
