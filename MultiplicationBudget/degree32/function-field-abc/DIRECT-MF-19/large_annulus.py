"""Physical large-K annulus: finite limiting zero set on the even axis.
All calculations here are exact over Q. Run with -B, assertions enabled.
"""

from functools import reduce
from itertools import combinations

import sympy as sp
from constant_fibre import A, D, G, J, Jw, K, L, P, T, beta, k, one, p, s3, u
from division import coeffs, names, ring, substitute
from flint import fmpq

rows = [s3, A, D, P, G, J, Jw]
odd = [1, 0, 1, 1, 1, 1, 2]
symbols = sp.symbols(" ".join(names))
a, b, l, U, W, H = symbols[:6]
kap = symbols[10]
Y = symbols[names.index("y")]


def sym(po):
    return sp.sympify(str(po).replace("^", "**"), locals=dict(zip(names, symbols)))


def monomial(row):
    return row.subs({i: 0 for i in range(11, len(names))})


def leading(row, d):
    poly = row.subs({i: 0 for i in range(11, len(names)) if names[i] != "y"}).subs(
        {"a": 1}
    )
    out = {}
    for ex, val in poly.to_dict().items():
        weight = ex[1] + ex[4] + ex[names.index("y")]
        assert weight >= d
        if weight == d:
            out[ex] = val
    return ring.from_dict(out)


def unit(polys, *gens):
    assert list(sp.groebner(polys, *gens, order="grevlex", domain=sp.QQ)) == [1]


leads = [leading(f, d) for f, d in zip(rows, odd)]


def check_centre():
    al = sp.symbols("alpha")
    scale = ring.gen(names.index("eta"))
    base = [
        k,
        s3,
        A + 2 * scale * p,
        D + 2 * scale * beta,
        P + 2 * scale * (T - 2 * p * beta),
    ]
    vals = [monomial(poly).subs({"u": 0, "w": 0, "g": 0}) for poly in base]
    # b != 0. The first and fifth equations force a != 0, alpha = 0.
    svals = [sym(vv).subs(symbols[names.index("eta")], al) for vv in vals]
    assert sp.expand(svals[0] - 2 * b * (5 * a**3 - 6 * a * l - b**2)) == 0
    assert svals[-1] == -40 * al * a * b
    unit([e.subs({a: 1, al: 0}) for e in svals] + [b * W - 1], b, l, kap, W)
    # First variation at b=0, scaled by max(|b|,|S13|).
    first = [
        leading(poly, i).subs({"u": 0, "w": 0, "g": 0})
        for poly, i in zip(base, [1, 1, 0, 1, 1])
    ]
    pol = [sym(vv).subs(symbols[names.index("eta")], al) for vv in first]
    for x, y in ((Y, b), (b, Y)):
        unit([e.subs(x, 1) for e in pol], y, al, kap, l)
    print("no mixed or linearized g pole / zero vector")


def origin():
    # First exclude u=0, w nonzero. Keep the complementary last row.
    axis = []
    for f in rows:
        val = sym(monomial(f).subs({"a": 1, "b": 0, "u": 0}))
        if val:
            axis.append(sp.cancel(val / W ** sp.Poly(val, W).terms()[-1][0][0]))
    unit(axis, H, W, l, kap)
    jac = sp.Matrix(
        [
            [sym(f.derivative(names.index(v))) for v in ("w", "b", "y")]
            for f in [leads[0], *leads[2:6]]
        ]
    ).subs(U, 0)
    base = sym(leads[1]).subs(U, 0)

    def minors(d):
        return [
            jac.extract(c, range(d)).det().expand() for c in combinations(range(5), d)
        ]

    unit([base, *minors(2)], H, l, kap)
    basis = sp.groebner([base, *minors(3)], H, l, kap, order="grevlex", domain=sp.QQ)
    assert basis.is_zero_dimensional
    print("u=0: first two columns independent, finite rank drop for three")


def remove_u(f):
    return f // u ** min(m[3] for m in f.to_dict())


def eliminate(f, index, row):
    cs = coeffs(f, index)
    return sum(
        (-row.subs({index: 0})) ** i * (2 * u) ** (len(cs) - 1 - i) * v
        for i, v in enumerate(cs)
    )


def gcd(lst):
    poly = reduce(lambda s, t: s.gcd(t), lst)
    assert poly
    return poly


def nonzero():
    assert leads[0].derivative(4) == leads[1].derivative(5) == 2 * u
    rem = [
        remove_u(eliminate(eliminate(t, 4, leads[0]), 5, leads[1])) for t in leads[2:6]
    ]
    cols = [(f.derivative(1), f.derivative(names.index("y"))) for f in rem]
    # First column must be nonzero in the open u K chart.
    fs = [c[0] for c in cols]
    rs = [remove_u(fs[0].resultant(poly, 10)) for poly in fs[1:]]
    uu = gcd([rs[0].resultant(r, 2) for r in rs[1:]])
    assert uu == uu.leading_coefficient() * u**12 * (u - 1) ** 10
    evs = [f.subs({"u": 1}) for f in fs]
    ls = gcd([evs[0].resultant(poly, 10) for poly in evs[1:]])
    assert ls == ls.leading_coefficient() * (L - 1) ** 2
    hs = gcd([poly.subs({"L": 1}) for poly in evs])
    assert hs == hs.leading_coefficient() * K
    print("u != 0: residual first column nonzero")
    dets = [remove_u(i * g - j * f) for (i, f), (j, g) in combinations(cols, 2)]
    pair = gcd([remove_u(dets[0].resultant(poly, 10)) for poly in dets[1:]])
    assert pair == pair.leading_coefficient() * (L - (u + 1) * fmpq(1, 2))
    end = [substitute(q, u=2 * L - one) for q in dets]
    assert all(not q.subs({"K": 0}) for q in end)
    assert (end[0] // K).resultant(end[1] // K, 10)
    top = [coeffs(d, 10)[-1] for d in dets[:2]]
    assert top[0].resultant(top[1], 2) == -708588 * u**4
    print("finite projection of all limiting even-axis zeros with u K != 0")


if __name__ == "__main__":
    assert __debug__
    check_centre()
    origin()
    nonzero()
