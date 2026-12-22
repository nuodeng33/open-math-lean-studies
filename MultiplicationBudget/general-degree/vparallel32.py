"""A parallel line missing the entire degree-51 wall. Run python -B vparallel32.py."""

import sympy as sp
from flint import nmod_mat, nmod_poly

from vertical_lines32 import a, c, chart, l


def verify(F, G, J):
    # Every h != 0 slope section is birational. The odd terms are triangular.
    K = sp.Symbol("K")
    angle = (4 * l**2 - K) / 3
    PK = sp.Poly(F.subs(a, angle) + 2 * c[10], l)
    QK = sp.Poly(G.subs(a, angle) + 2 * c[12], l)
    assert (PK.degree(), QK.degree()) == (10, 12)
    assert PK.LC() == sp.Rational(859664, 243) and QK.LC() == sp.Rational(38054224, 729)
    assert not PK.nth(9)
    sub = {}
    for j, w in zip(
        (3, 5, 7, 9),
        (-sp.Rational(4624, 27), -sp.Rational(80, 3), -sp.Rational(16, 3), -2),
    ):
        assert sp.expand(PK.nth(10 - j).subs(sub) - w * c[j]) == 0
        sub[c[j]] = 0
    print("Slope pair of degrees 10 and 12. Odd pivots nonzero at each stage.")
    # Force five real roots with the same value of 4*l^2 - 3*a.
    roots = [sp.Rational(n, 10) for n in (-5, -2, 1, 4, 9)]
    points = [{l: t, a: (4 * t * t - 4) / 3} for t in roots]
    variables = (*c[2:11], c[12])
    M, rhs = sp.linear_eq_to_matrix(
        [f.xreplace(row) for row in points for f in (F, G)], variables
    )
    assert M.det() != 0
    data = dict(zip(variables, M.inv() * rhs))
    assert (
        data[c[9]] < 0 and data[c[3]] != 0 and data[c[2]] * data[c[3]] != 2 * data[c[5]]
    )
    f, g, j = [p.subs(c[13], (4 - c[2] / 2) * c[11]).xreplace(data) for p in (F, G, J)]
    for row, lo in zip(points, (-9, -2, -32, -18, 34)):
        assert f.xreplace(row) == g.xreplace(row) == 0 and lo < j.xreplace(row) < lo + 1
    factors = sp.Poly(sp.prod(l - t for t in roots), l)
    fixed = {**data, K: 4}
    polys = [
        sp.Poly((t.as_expr() - 2 * rhs).xreplace(fixed), l)
        for t, rhs in ((PK, c[10]), (QK, c[12]))
    ]
    assert polys[0].gcd(polys[1]).monic() == factors
    sres = sp.subresultants(f, g, a)
    R = sp.Poly(sres[-1], l)
    assert R.degree() == 51 and R.gcd(R.diff()).degree() == 0
    assert len(R.intervals()) == 5
    print("Five real solutions, all slope 4-c2/2, distinct from the specified line.")
    U = sp.Poly(sres[-2], a)
    assert U.degree() == 1
    Den = sp.Poly(U.nth(1), l)
    Num = sp.Poly(-U.nth(0), l)
    R = R.monic()
    Q = R.exquo(sp.Poly(sp.prod(l - t for t in roots), l))
    assert Q.degree() == 46
    p = 65521
    assert sp.isprime(p)

    def mod(x):
        x = sp.Rational(x)
        return (int(x.p) * pow(int(x.q), -1, p)) % p

    def convert(poly):
        return nmod_poly([mod(v) for v in reversed(poly.all_coeffs())], p)

    r = convert(R)
    q = convert(Q)
    assert r.gcd(r.derivative()).degree() == 0

    def inv(u):
        d, v, _ = u.xgcd(q)
        assert d.is_one()
        return v

    aa = (convert(Num) * inv(convert(Den))) % q
    ll = nmod_poly([0, 1], p)

    def ev(poly):
        return (
            sum(mod(v) * (aa**i) * (ll**k) for (i, k), v in sp.Poly(poly, a, l).terms())
            % q
        )

    assert not ev(f) and not ev(g)
    m = sp.diff(j, c[11])
    assert sp.expand(m - 2 * (4 * l**2 - 3 * a - 4)) == 0
    x = (-ev(j.subs(c[11], 0)) * inv(ev(m))) % q
    cols = []
    u = nmod_poly([1], p)
    for _ in range(46):
        cols.append([int(u[i]) for i in range(46)])
        u = (x * u) % q
    rank = nmod_mat(cols, p).rank()
    assert rank == 46
    print(
        "The other 46 intersection parameters are all distinct and nonreal. Modular power rank",
        rank,
    )


if __name__ == "__main__":
    verify(*chart())
