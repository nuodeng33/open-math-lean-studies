"""Stable six-product selection at the tilted-square axis. Run beside square_signed32_check.py."""

import sympy as s

from square_signed32_check import H, Q, g, j, pol, solve, system


def data(M):
    K, items = solve(M)
    (B, db), (A, da), (N, dn) = items
    h = pol(H)
    assert (db, da, dn) == (K * h**5, K * h**4, K * h**3)
    b0, b2, b6 = B[0], B[2], B[6]
    a0, a2, n0, n2 = A[0], A[2], N[0], N[2]
    assert A[6].is_zero and N[6].is_zero
    X, Y = [[pol(s.cancel(M[k, i] * H**4)) for i in (0, 1, 2, 4)] for k in (0, 2)]
    assert X[0] * Y[1] - X[1] * Y[0] == K and not M[0, 8] and not M[2, 8]
    c0, c2 = [X[1] * Y[i] - Y[1] * X[i] for i in (2, 3)]
    d0, d2 = [X[i] * Y[0] - Y[i] * X[0] for i in (2, 3)]
    r0 = pol(j * (4 * j**2 + 3))
    assert b6 == r0 * K * h**4
    v0 = pol(6 * j**2 + Q(3, 2)) * h**2 - r0**2

    def wa(c, d):
        return r0 * (r0 * h**2 * d + v0 * c)

    w0, w2 = wa(c0, d0), wa(c2, d2)

    def guards(u, v):
        # The two guards multiplied by 2WA, then K^2H^4 or K^2H^6 and u^2.
        P = w0 * u + w2 * v
        T = Q(3, 2) * K * u + 12 * (d0 * u + d2 * v)
        L = -pol(j) * T - 2 * (c0 * u + c2 * v)
        n = n0 * u + n2 * v
        return 2 * P * T + h * n * L, h**2 * (2 * P * T + 2 * h * n * L) + n**2

    GP = []
    for x, y, z in zip(guards(1, 8), guards(1, 9), guards(0, 1), strict=True):
        GP.extend([x, y - x - z, z])
    GN = guards(b2, -b0)
    P0 = pol(g**2 - (2 * j * j + 1) * g - j * j / 2 + Q(1, 8))
    beta = pol(-8 * g**3 + 6 * g**2 - (8 * j**4 + 18 * j**2 + 1) * g + 4 * j**4 + j**2)
    assert s.cancel(M[1, 5] - P0.as_expr() / 2) == 0
    tests = [
        K,
        beta,
        b0,
        b2,
        3 * b2 - 128 * b6,
        c0,
        c2,
        w0,
        w2,
        n0,
        n2,
        c0 * b2 - c2 * b0,
        n0 * b2 - n2 * b0,
        3 * P0 * b2**2 - b0**2,
        *GP,
        *GN,
    ]
    return tests, ((b0, b2, b6, db), (a0, a2, da), (n0, n2, dn))


def certificate(F, tests):
    degrees = []
    for p in tests:
        assert not p.is_zero
        # On F=0 and j>=1 the factor H is a unit.
        while True:
            u, v = divmod(p, pol(H))
            if not v.is_zero:
                break
            p = u
        d = F.resultant(p).set_domain("QQ")
        sh = d.shift(1).all_coeffs()
        assert all(z * sh[0] > 0 for z in sh)
        degrees.append(int(s.sign(sh[0])) * d.degree())
    print("Shift-certified resultant degrees with signs", degrees)


def signs(F, J, positive):
    f0 = F.eval(j, J).set_domain("QQ")
    iv = f0.intervals(eps=Q(1, 10**150))
    assert len(iv) == 2 and all(m == 1 for _, m in iv)
    (lo, hi), _ = iv[int(positive)]
    assert (lo > J**2 + Q(1, 2)) if positive else (-1 < lo < hi < 0)

    def sign(p):
        q = p.eval(j, J).set_domain("QQ") % f0
        assert not q.is_zero and q.count_roots(lo, hi) == 0
        return int(s.sign(q.eval(lo)))

    return sign


def branches(F):
    # A positive root beyond H=0 and another root in (-1,0).
    assert (
        s.expand(
            F.as_expr().subs(g, j * j + Q(1, 2))
            + j * j * (4 * j * j + 3) ** 2 * (32 * j**4 + 30 * j * j + 1)
        )
        == 0
    )
    assert all(c > 0 for c in s.Poly(F.as_expr().subs(g, -1), j).coeffs())
    assert all(c < 0 for c in s.Poly(F.as_expr().subs(g, 0), j).coeffs())
    assert all(c > 0 for c in s.Poly(s.Poly(F.as_expr(), g).LC(), j).coeffs())
    # The negative discriminant excludes further real roots.
    disc = s.Poly(s.discriminant(F.as_expr(), g), j).shift(1)
    assert all(y < 0 for y in disc.all_coeffs())
    print("Two simple real branches on j>=1, H nonzero")


def endpoints(F, tests, triples):
    (b0, b2, b6, db), (a0, a2, da), (n0, n2, dn) = triples
    K, beta, _, _, p8, c0, c2, w0, w2, _, _, cn, nn, pp, *gg = tests
    plus = signs(F, 1, True)
    assert plus(K) < 0 and plus(beta) < 0
    for p in (b0, b2, b6, p8):
        assert plus(p) == plus(db)
    for p in (c0, c2, w0, w2):
        assert plus(p) == plus(K)
    for p in (n0, n2):
        assert plus(p) == plus(dn)
    assert all(plus(p) > 0 for p in gg[:6])
    assert plus(b2 - 112 * b6) == plus(b6)
    for a, n in [(a0, n0), (a2, n2)]:
        assert plus(a + 56 * n * pol(H)) == plus(da)
    print("Positive branch, j=1, b2/r>112, a_i+56n_i>0, both guards positive for u>=8")
    for J, want in [(1, 1), (2, -1)]:
        neg = signs(F, J, False)
        assert (
            neg(K) < 0 and neg(beta) > 0 and neg(b0) == -neg(db) and neg(b2) == neg(db)
        )
        assert neg(cn) == neg(K * b2) and neg(nn) == -neg(dn * b2) and neg(pp) > 0
        assert all(neg(p) < 0 for p in gg[6:])
        p = (a0 * b2 - a2 * b0) * b2**2
        q = nn * b0**2 * pol(H)
        for u in (3 * p, 3 * p + q):
            assert neg(u) == want * neg(da * b2)
        print(
            "Negative branch, j =",
            J,
            "endpoint signs at d=0 and d=1/3",
            want,
            "both guards negative after clearing",
        )


def infinity(F, triples):
    m = s.Poly(3 * g**3 - 9 * g**2 - g - 1, g, domain="QQ")
    assert m(3) < 0 < m(4) and m.count_roots(0, s.oo) == 1

    def lead(p):
        n = max(2 * a + b for (a, b), v in p.terms())
        return n, s.Poly(
            sum(v * g**a for (a, b), v in p.terms() if 2 * a + b == n), g, domain="QQ"
        )

    assert lead(F) == (10, 64 * m * s.Poly(g, g, domain="QQ"))

    def first(p):
        n, a = lead(p)
        q = a % m
        assert not q.is_zero and all(x * q.LC() > 0 for x in q.all_coeffs())
        return n, int(s.sign(q.LC()))

    out = []
    for *row, den in triples:
        e, z = first(den)
        for x in row:
            k, w = first(x)
            out.append((k - e, z * w))
    assert out == [(5, 1), (3, 1), (1, 1), (5, -1), (3, -1), (1, 1), (-1, 1)]
    print("Positive end powers and signs", out)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    F, M = system()
    branches(F)
    tests, triples = data(M)
    certificate(F, tests)
    endpoints(F, tests, triples)
    infinity(F, triples)
    print("PASS")
