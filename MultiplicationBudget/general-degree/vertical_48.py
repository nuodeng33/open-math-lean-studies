"""Real vertical directions in histories 48, 54 and 57.
Uses integer polynomials and rational isolating intervals in SymPy.
"""

from itertools import combinations

import sympy as sp

if not __debug__:
    raise RuntimeError("enable assertions")

a, b, c, n, z, x = sp.symbols("a b c n z x")
W = x**4 + x**3 + a * x**2 + b * x + c


def divide(U, V):
    q, r = sp.div(U, V, x)
    r += q.coeff(x, 0) * V
    q = sp.expand(q - q.coeff(x, 0))
    r = sp.expand(r)
    assert sp.factor(q * V + r - U) == 0
    return q, r


def chart54():
    Q, R = divide(x**14 - n * (x**5 - x**6 / 2), W)

    def f(i):
        return Q.coeff(x, i)

    rows = [f(7), f(6) + f(5) / 2, f(4) - f(3), R.coeff(x, 4) - R.coeff(x, 3)]
    assert sp.expand(rows[0] - (2 * a - 1 - b)) == 0
    s, t, u = [sp.factor(g.subs(b, 2 * a - 1)) for g in rows[1:]]
    assert sp.factor(s - a * (3 * a - 2) / 2) == 0
    assert sp.factor(t - ((4 * a - 5) * c + a**3 - 7 * a**2 + 9 * a - 3)) == 0
    coeff = sp.factor(u.diff(n))
    assert sp.factor(coeff - (1 - a)) == 0
    print("54, two simple roots. Last pivot", coeff)


def chart57():
    psi = sp.symbols("psi")
    Q, R = divide(x**14, x**5 - psi * x**4 - psi * x**3 + a * x**2 + b * x + c)
    assert Q.coeff(x, 7) == psi**2 + psi
    assert sp.factor(Q.coeff(x, 6).subs(psi, -1)) == 1 - a
    F = sp.expand((Q.coeff(x, 4) - Q.coeff(x, 3)).subs({a: 1, psi: -1}))
    G = sp.factor(
        (R.coeff(x, 3) - R.coeff(x, 4)).subs({a: 1, psi: -1, c: b - sp.Rational(1, 3)})
    )
    assert F == -1 + 3 * b - 3 * c and sp.expand(G) == 2 * b**2 - 2 * b + sp.Rational(
        1, 3
    )
    print("57, two simple real factors at the eight", G)


def chart48():
    gamma = 2 * z * (z - 6) / (5 * z - 18)
    Delta = sp.factor(3 * gamma - 2 * z)
    p = sp.factor(gamma - 6 + z)
    assert sp.factor((z - 6) * Delta + 2 * z * gamma) == 0
    cover = x**8 + 2 * x**7 + gamma * x**6 + Delta * x**5
    Q, R = divide(x**14 - n * cover, W)

    def f(i):
        return Q.coeff(x, i)

    rows = [
        f(8) - f(5) / Delta - p,
        f(7) - 2 * f(5) / Delta,
        f(6) - gamma * f(5) / Delta,
        f(4) - f(3),
        R.coeff(x, 4) - R.coeff(x, 3),
    ]
    S = {}
    for k, unknown, fac in [(1, b, 2), (2, c, gamma)]:
        eq = sp.factor((rows[k] - fac * rows[0]).subs(S))
        assert sp.factor(eq.diff(unknown) + 1) == 0
        S[unknown] = sp.factor(eq.subs(unknown, 0))
    P, Q, T = [sp.factor(rows[i].subs(S)) for i in [0, 3, 4]]
    assert n not in P.free_symbols | Q.free_symbols
    assert not T.diff(n, 2)
    F = sp.cancel(P * (4 * z**2 * (5 * z - 18)))
    G = sp.cancel(Q * (5 * z - 18) ** 3)
    assert F.is_polynomial(z, a) and G.is_polynomial(z, a)
    B = sp.Poly(F, a)
    assert B.degree() == 2 and sp.factor(B.LC()) == 7 * (5 * z - 18) ** 2
    rho = (
        196 * z**6
        - 4543 * z**5
        + 41980 * z**4
        - 198620 * z**3
        + 511488 * z**2
        - 684288 * z
        + 373248
    )
    assert sp.expand(sp.rem(G, F, a) + 2 * rho) == 0
    assert sp.gcd(rho, rho.diff(z)) == 1
    dn = sp.factor(T.diff(n))
    print("48 quadratic leading coefficient", sp.factor(B.LC()))
    assert sp.gcd(sp.resultant(F, dn.as_numer_denom()[0], a), rho) == 1
    discr = sp.discriminant(F, a)
    assert sp.gcd(rho, z * (5 * z - 18) * (z - 6) * (7 * z - 18)) == 1
    print("Simple sextic", rho)
    assert sp.Poly(rho, z).count_roots() == 4
    # Brackets for the four direction pairs (in thousandths) and chord slopes.
    mids = [(858, 723), (634, -2700), (-14, -2927), (-53, -757)]
    box = sp.Rational(1, 1000)
    for z0, (a0, b0) in zip(
        [22088397, 26466381, 61743536, 67087333], mids, strict=True
    ):
        left = sp.Rational(z0, 10000000)
        right = left + sp.Rational(1, 10000000)
        assert rho.subs(z, left) * rho.subs(z, right) < 0
        tests = [discr]
        for form, mid in [(gamma / Delta, a0), (-1 / p, b0)]:
            offset = sp.cancel(form - sp.Rational(mid, 1000))
            u, v = offset.as_numer_denom()
            tests.append(v * v * box**2 - u * u)
        for g in tests:
            assert sp.Poly(g, z).count_roots(left, right) == 0 and g.subs(z, left) > 0
        print("root bracket", left, right, "direction numerators within 1 of", a0, b0)
    ranges = []
    for i, j in combinations(range(4), 2):
        x0, y0 = mids[i]
        x1, y1 = mids[j]
        assert abs(x1 - x0) > 2
        ends = [sp.Rational(y1 - y0 + s, x1 - x0 + t) for s in [-2, 2] for t in [-2, 2]]
        assert all(min(ends) > r or max(ends) < l for l, r in ranges)
        ranges.append((min(ends), max(ends)))
    print("Pairwise disjoint chord slopes", ranges)


if __name__ == "__main__":
    chart54()
    chart57()
    chart48()
    print("PASS")
