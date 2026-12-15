"""B-SEVEN. Exact projective directions, local signs and infinity coefficients.
Python 3.12, SymPy 1.14 and python-flint 0.9.0. No external data.
"""

from collections import Counter

import sympy as S
from flint import fmpq, fmpq_poly

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

A, d, r, c = S.symbols("A d r c")
D = [S.S.One, A, d, r, c]


def series(power):
    y = [S.S.One]
    for j in range(1, 14):
        y.append(
            S.expand(
                sum(
                    ((1 + power) * i - j) * D[i] * y[j - i]
                    for i in range(1, min(j, 4) + 1)
                )
                / j
            )
        )
    return y


def rows(f, g):
    return [
        2 * (f[8] + A * f[7]),
        2 * (f[9] + A * f[8] + d * f[7]),
        -2 * g[13] + 3 * A * g[12] + (3 * d - 15 * A**2 / 4) * g[11],
        2 * f[7],
        g[11],
    ]


f = series(-S.S.Half)
g = series(S.S.Half)
P, Q, F, R, G = lead = [S.expand(x) for x in rows(f, g)]
for z, w in zip(lead, [8, 9, 13, 7, 11]):
    assert all(
        i + 2 * j + 3 * k + 4 * h == w
        for (i, j, k, h), q in S.Poly(z, A, d, r, c).terms()
    )


def poly(t):
    return fmpq_poly([fmpq(str(x)) for x in S.Poly(t, d).all_coeffs()[::-1]])


def powers(x, modulus):
    t = [fmpq_poly([1])]
    for _ in range(14):
        t.append((t[-1] * x) % modulus)
    return t


def interval_sign(t, l, u):
    # Horner operations with exact rational endpoints.
    a = b = fmpq(0)
    for coeff in t.coeffs()[::-1]:
        w = (a * l, a * u, b * l, b * u)
        a, b = coeff + min(w), coeff + max(w)
    assert a > 0 or b < 0
    return 1 if a > 0 else -1


def ordinary():
    expr = [q.subs(A, 1) for q in lead]
    b = S.groebner(expr[:3], r, c, d, domain=S.QQ, order="grevlex")
    assert b.is_zero_dimensional
    gb = list(b.fglm(order="lex"))
    assert len(gb) == 3
    row_r, row_c, p = gb
    rr = S.expand(r - row_r)
    cc = S.expand(c - row_c)
    assert all(t.free_symbols <= {d} for t in [rr, cc, p])
    assert S.degree(p, d) == 38 and S.gcd(p, S.diff(p, d)) == 1
    pt = poly(p)
    rt = powers(poly(rr), pt)
    ct = powers(poly(cc), pt)

    def act(t):
        ans = fmpq_poly()
        for (i, j), coeff in S.Poly(S.expand(t), r, c).terms():
            ans += poly(coeff) * rt[i] * ct[j]
        return ans % pt

    assert all(not act(x) for x in expr[:3])
    J = S.Matrix(expr[:3]).jacobian([r, c, d])
    terms = [
        act(expr[3]),
        act(expr[4]),
        act(series(-3 * S.S.Half)[3].subs(A, 1)),
        act(S.expand(J.det())),
    ]
    assert all(pt.gcd(x).degree() == 0 for x in terms)
    sol = S.intervals(p, eps=S.Rational(1, 10**180))
    print("A=1 chart: 38 simple complex directions,", len(sol), "real.")
    counts = Counter()
    for (l, u), mult in sol:
        assert mult == 1
        sr, sg, sh, sj = [interval_sign(t, fmpq(str(l)), fmpq(str(u))) for t in terms]
        assert sh != 0
        counts[-sr * sg, sj] += 1
    print("Counts by sign of physical R, reduced Jacobian", sorted(counts.items()))
    assert counts == {(1, 1): 5, (1, -1): 5, (-1, 1): 2, (-1, -1): 4}


pstar = 48 * c**2 - 120 * c + 35


def red(x):
    p, q = S.cancel(x).as_numer_denom()
    return S.factor(S.rem(p * S.invert(q, pstar, c), pstar, c))


def exceptional():
    # At A=0, Q=0 forces r=0 if d=0. For d=1, r != 0:
    v = (5 - 36 * c) / 10
    p, q, z = [S.cancel(t.subs({A: 0, d: 1})) for t in lead[:3]]
    assert S.expand(Q.subs({A: 0, d: 0}) + 5 * r**3 / 8) == 0
    assert S.expand(q + r * (r * r - v) * S.Rational(5, 8)) == 0
    assert S.gcd(p.subs(r * r, v), S.cancel(z / r).subs(r * r, v)) == 1
    assert S.expand(P.subs({A: 0, r: 0, d: 0}) - 3 * c * c / 4) == 0
    assert S.expand(p.subs(r, 0) - pstar / 64) == 0
    assert all(not t.subs({A: 0, r: 0}) for t in (Q, F, R, G))
    pivot = S.Matrix([Q, F, R, G]).jacobian([A, r]).subs({A: 0, r: 0, d: 1})
    det = red(pivot[:2, :2].det())
    assert S.expand(det + (14404 * c - 4865) / 768) == 0
    assert S.Poly(pstar, c).is_irreducible
    intervals = S.intervals(pstar, eps=S.Rational(1, 10**8))

    def signs(x):
        t = poly(x.subs(c, d))
        return [interval_sign(t, fmpq(str(l)), fmpq(str(u))) for (l, u), _ in intervals]

    assert signs(det * S.diff(pstar, c)) == [-1, -1]
    for i in (3, 5, 7):
        df = [S.S.Zero] * i + [v / 2 for v in f[:-i]]
        dg = [S.S.Zero] * i + [v / 2 for v in g[:-i]]
        rhs = S.Matrix(rows(df, dg)[1:]).subs({A: 0, r: 0, d: 1})
        val = [
            red(x)
            for x in rhs[2:, 0] - pivot[2:, :2] * pivot[:2, :2].inv() * rhs[:2, 0]
        ]
        print("p =", i, "R_p, G_p", val)
        assert [signs(x) for x in val] == {
            3: [[1, 1], [1, -1]],
            5: [[-1, 1], [-1, -1]],
            7: [[1, -1], [1, 1]],
        }[i]


if __name__ == "__main__":
    ordinary()
    exceptional()
