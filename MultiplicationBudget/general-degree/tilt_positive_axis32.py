"""Two compact negative-t rectangles for the boundary with c=1/4, z positive."""

from itertools import product

import sympy as s

from square_signed32_check import H, Q, g, j, leads, pol, real_cut, solve, system

left = Q(13, 100)
right = Q(7, 50)


def signs(F, item, J, sign):
    A, den = item
    fg = F.eval(j, J).set_domain("QQ")
    ivs = [(x, y) for (x, y), k in fg.intervals(eps=Q(1, 10**90)) if -1 < x < y < 0]
    assert len(ivs) == 1
    x, y = ivs[0]

    def sg(P):
        p = P.eval(j, J).set_domain("QQ") % fg
        assert not p.is_zero and p.count_roots(x, y) == 0
        return int(s.sign(p.eval(x)))

    d = sg(den)
    assert d == sign
    assert sg(A[0]) == d
    assert sg(A[2] - Q(1, 25) * den) == d
    assert sg(A[3]) == sg(A[4]) == d
    assert sg(den - 16 * A[3]) == sg(den - 16 * A[4]) == d
    assert sg(-3 * A[5] - den) == d
    assert A[6].is_zero
    print("j", J, "all coefficient bounds for L passed")


def edge(F, B):
    ps, _ = B
    count = []
    for w, x, y in product([0, Q(1, 21)], [-Q(1, 230), Q(1, 230)], [0, Q(1, 1344)]):
        p = ps[0] + ps[2] - 8 * w * ps[3] + 16 * x * ps[4] - 32 * y * ps[5]
        p = p.exquo(p.gcd(pol(H**16 * j**3)))
        lin, R = F.subresultants(p)[-2:]
        assert lin.degree(g) == 1
        a, b = [s.Poly(lin.as_expr().coeff(g, i), j) for i in (1, 0)]
        R = s.Poly(R.as_expr(), j, domain="QQ")
        assert R == F.resultant(p)
        hits = 0
        for (l, r), m in R.intervals(eps=Q(1, 10**24), inf=0, sup=left):
            if r <= 0 or l > left:
                continue
            assert 0 < l < r < left and m == 1

            def sign_on(piece, lo=l, hi=r):
                vals = [(c * lo**i, c * hi**i) for (i,), c in piece.terms()]
                if sum(min(pair) for pair in vals) > 0:
                    return 1
                assert sum(max(pair) for pair in vals) < 0
                return -1

            assert sign_on(a) * sign_on(b) < 0
            hits += 1
        assert hits == 1
        count.append(R.degree())
        assert -Q(1, 16) - 8 * x < 0
    print("Eight edge resultants, degrees", count)
    print("Each has one candidate in (0,13/100], all have g positive")


def ends(F, K, rows):
    B0, A0, _ = leads(F, K, rows, 0)
    B1, A1, _ = leads(F, K, rows, 1)
    v, w, x, y, z = s.symbols("v w x y z")

    def ev(p):
        return s.expand(
            sum(
                e * k * (-v) ** i
                for i, (k, e) in enumerate(
                    zip([1, 0, Q(1, 4), w, x, y, z], p, strict=True)
                )
            )
        )

    assert (
        s.expand(
            s.cancel(ev(B0) / j).subs(j, 0)
            - Q(3, 16)
            + v**2 / 16
            + x * v**4 / 2
            + 3 * z * v**6
        )
        == 0
    )
    assert s.expand(ev(A0).subs(j, 0) + w * v**3 / 16 - y * v**5) == 0

    def lead(p, h, k):
        T = s.Symbol("T")
        poly = s.Poly(
            s.expand(ev(p).subs({j: T**h, v: v * T**k}, simultaneous=True)), T
        )
        return poly.degree(), poly.LC()

    assert lead(B1, 1, 0) == (3, -12 + Q(5, 2) * v**2)
    assert lead(A1, 1, 0) == (3, Q(45, 2) - Q(9, 2) * v**2)
    assert lead(B1, 1, 1) == (7, 4 * y * v**5 - 2 * z * v**6)
    assert lead(A1, 1, 1) == (7, -9 * y * v**5)
    assert lead([e if i != 5 else 0 for i, e in enumerate(B1)], 2, 1) == (
        8,
        Q(5, 2) * v**2 - 2 * z * v**6,
    )
    assert lead([e if i != 5 else 0 for i, e in enumerate(A1)], 2, 1) == (
        8,
        -Q(9, 2) * v**2,
    )
    assert Q(45, 2) - Q(9, 2) * Q(24, 5) == Q(9, 10)
    print("Origin limit, bounded and two escaping scales verified")


def inequalities():
    v = s.symbols("v")
    p = s.Poly(v**3 / 3 - v**2 / 16 - v / 16 + Q(1, 50), v)
    assert p(0) > 0 and p.count_roots(0, s.oo) == 0
    assert Q(1, 100) - Q(8, 21 * 50) > 0
    assert Q(1, 100) - Q(1, 16) * (Q(2, 21) + Q(4, 230)) > 0
    assert 230**2 < 128 * 21**2
    assert -Q(1, 16) + Q(4, 230) < 0
    print("Pointwise lower bounds for both rectangles verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    F, M = system()
    K, rows = solve(M)
    real_cut(F, K, [(128, -1), (248, -1), (266, -1)])
    real_cut(F, rows[0][0][0], [(122, -1), (133, 1), (249, -1), (255, -1), (566, -1)])
    signs(F, rows[1], left, -1)
    signs(F, rows[1], right, -1)
    edge(F, rows[0])
    ends(F, K, rows)
    inequalities()
    print("PASS")
