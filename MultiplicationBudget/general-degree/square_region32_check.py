"""Independent check of the rank and three small-angle balances at degree 32."""

from functools import lru_cache

import sympy as s
from flint import fmpq, fmpq_mpoly_ctx

import square_zero32 as raw

J, H, r, v, C, M, dlt = s.symbols("J H r v C M dlt")
b, c, w, x, y, z, d0 = raw.b0, raw.c0, raw.h, raw.x0, raw.y0, raw.z0, raw.rho
labels = (b, c, w, x, y, z)


def weighted_rows():
    src = raw.rows()
    # Normalize the unsolved monomials before identifying the stationary locus.
    weights = [1, 2, 1, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 3, 4]
    vars0 = raw.syms[2:17]
    f, d = raw.f, raw.d
    al = H * v + r**2 - 6 * J**2 - 3 * dlt / 2
    et = H * r - 4 * J**3 - (2 * al + 3 * dlt) * J
    substitutions = {
        raw.j: J,
        raw.g: H / 2 + al + J**2 + dlt / 2,
        raw.W: r * f,
        raw.V: r * d + v * f * f,
        raw.alpha: al,
        raw.eta: et,
    }

    def hom(i, k):
        pp = src[i].xreplace(dict.fromkeys(raw.layer2, 0))
        terms = []
        for idx, coeff in s.Poly(pp, *vars0).terms():
            excess = k - sum(m * n for m, n in zip(idx, weights, strict=True))
            assert excess >= 0 and excess % 2 == 0, (i, k, excess, idx)
            terms.append(
                coeff
                * dlt ** (excess // 2)
                * s.prod(zz**n for zz, n in zip(vars0, idx, strict=True))
            )
        return s.expand(s.Add(*terms).xreplace(substitutions))

    assert hom(0, 4) == hom(2, 4) == 0
    beta = s.cancel(hom(9, 5) / f)
    theta = s.cancel((hom(8, 5) - d * beta) / f**2)
    assert not any(t.has(f, d) for t in (beta, theta))
    T = s.expand(r * theta - v * beta)
    out = []
    for i, k in ((4, 4), (5, 5), (1, 8), (6, 7)):
        P = hom(i, k)
        if i == 1:
            P = s.cancel(P / f)
        p = s.Poly(P, f, d)
        assert set(p.monoms()) <= {(0, 0), (3, 0), (1, 1)}
        row = p.nth(3, 0) * C + p.nth(1, 1) * M + p.nth(0, 0)
        assert s.Poly(row, C, M, *labels).total_degree() == 1
        out.append(row)
    assert out[0].diff(M) == -2 * H * v
    assert out[2].diff(z) == r
    assert not (out[0] + out[1] + out[2]).has(d0)

    def aux(idx, deg):
        p = s.Poly(hom(idx, deg), f, d)
        return p.nth(3, 0) * C + p.nth(1, 1) * M + p.nth(0, 0)

    n = aux(11, 3)
    U = aux(10, 6)
    R = U - n * theta / v
    F, G, Q, L = out
    assert s.expand(Q - r * U + n * beta) == 0
    assert s.expand(L.diff(w) - hom(7, 4) / 2) == 0
    assert F.diff(x) == G.diff(y) == R.diff(z) == 1
    assert not F.has(y, z) and not G.has(z) and not L.has(x, y, z)
    flip = {p: -p for p in [J, r, C, b, w, y]}
    for row, sgn in [(T, 1), (F, 1), (G, -1), (L, -1), (R, 1)]:
        assert s.cancel(row.xreplace(flip) - sgn * row) == 0
    origin = {
        J: 0,
        H: -1,
        dlt: 1,
        r: 0,
        v: -s.Rational(3, 2),
        d0: 0,
        c: 0,
        w: 0,
        x: 0,
        y: 0,
        z: 0,
    }
    root = s.solve([F.xreplace(origin), G.xreplace(origin)], (C, M), dict=True)[0]
    assert s.expand(R.xreplace(origin).xreplace(root)) == -s.Rational(1, 16)
    assert s.expand(L.xreplace(origin).xreplace(root)) == -3 * b / 16
    print("Row parity, label pivots and initial section verified")
    return T, beta, hom(7, 4), out + [n]


def raw_shape(T, beta, P):
    a, eta, h0 = s.symbols("a eta h0")
    k = 6 * J**2 + a + 3 * dlt / 2
    n = 4 * J**3 + (2 * a + 3 * dlt) * J + eta
    ss = {r: n / H, v: (k - (n / H) ** 2) / H}
    F = s.cancel((2 * H**3 * T).xreplace(ss))
    E = s.cancel((H * beta).xreplace(ss))
    Q = s.cancel((4 * P).xreplace(ss))
    assert (
        s.expand(
            Q
            - (
                H**2
                - 4
                * (
                    J**4
                    + (a + 3 * dlt / 2) * J**2
                    + eta * J
                    + d0
                    + a * dlt / 4
                    + dlt**2 / 8
                )
            )
        )
        == 0
    )
    ref = (
        2 * k * h0**4
        + (12 * n * J - 2 * k * k) * h0**3
        + (k * k * dlt - k * dlt**2 / 2 - 10 * n * n - 6 * n * J * dlt) * h0 * h0
        + 6 * k * n * n * h0
        - k * n * n * dlt
        - 8 * n**3 * J
        + n * n * dlt**2 / 2
    )
    assert s.expand(F - ref.subs(h0, -H)) == 0
    # Compute each projected norm by even and odd parts in the two roots of H^2.
    Q = Q.subs(dlt, 1)
    L = -Q.subs(H, 0)

    def norm(p):
        f = s.Poly(p.subs(dlt, 1), H)
        A = sum(f.nth(i) * L ** (i // 2) for i in range(0, f.degree() + 1, 2))
        B = sum(f.nth(i) * L ** (i // 2) for i in range(1, f.degree() + 1, 2))
        return s.expand(A * A - L * B * B)

    n0, n1 = norm(E), norm(F)
    assert s.degree(n0, J) == 10 and n0.coeff(J, 10) == -480
    zero = {a: 0, eta: 0, d0: 0}
    assert s.gcd(n0.xreplace(zero), n1.xreplace(zero)) == 1
    print(
        "Raw shape and two quadratic norms, degree ten and coprime specialization verified"
    )


class Truncation:
    def __init__(self, n, names):
        self.n = n
        ctx = fmpq_mpoly_ctx.get(tuple(names.split()))
        self.one = ctx.constant(1)
        self.gens = ctx.gens()
        self.ctx = ctx

    def cut(self, x0):
        return self.ctx.from_dict({k: y for k, y in x0.terms() if k[0] <= self.n})

    def mul(self, *args):
        a = self.one
        for b0 in args:
            a = self.cut(a * b0)
        return a

    def inv(self, a, constant):
        s0 = self.one / constant
        q0 = self.one - self.mul(s0, a)
        accum = s0
        for _ in range(self.n):
            accum = s0 + self.mul(q0, accum)
        assert self.mul(accum, a) == self.one
        return accum

    def ev(self, expr, subst):
        @lru_cache(None)
        def op(p0):
            if p0.is_Number:
                return self.ctx.constant(fmpq(str(p0)))
            if p0.is_Symbol:
                return subst[p0]
            if p0.is_Add:
                return sum((op(x0) for x0 in p0.args), self.one * 0)
            if p0.is_Mul:
                return self.mul(*(op(x0) for x0 in p0.args))
            assert p0.is_Pow and p0.exp.is_Integer and p0.exp > 0
            return self.mul(*([op(p0.base)] * int(p0.exp)))

        return op(expr)

    def solve(self, T, base, h0, kk, nn):
        hh = h0 * self.one
        for i in range(self.n + 1):
            ih = self.inv(hh, h0)
            rr = self.mul(nn, ih)
            vv = self.mul(kk - self.mul(rr, rr), ih)
            vals = base | {H: hh, r: rr, v: vv}
            diff = self.ev(T, vals)
            assert all(k[0] > i for k, _ in diff.terms())
            hh += diff / h0
        assert not diff
        return vals


def rank(T, rows):
    q = Truncation(2, "t P e")
    t, P, e = q.gens
    d = t * t
    kk = 1 + 4 * P**2 + 3 * d / 2
    nn = 2 * P + 3 * P * d + e * t
    sol = q.solve(T, {J: P, dlt: d}, -1, kk, nn)

    def det(R):
        F = rows[0]
        return q.ev(F.diff(C) * R.diff(M) - F.diff(M) * R.diff(C), sol)

    assert det(rows[1]) == d * (
        4 * e**2 * (8 * P**2 - 3) * (32 * P**4 - 20 * P**2 + 1) - 2
    )
    assert all(k[0] >= 2 for k, _ in (det(rows[2]) + 4 * P * e * t).terms())
    print("Two scaled minors from the undivided rows verified")


def face(T, rows, k, n):
    # q=u t, j^{-2}=t^k. Keep all coefficients of t through the indicated order.
    ring = Truncation(n, "t u A B D b c w x Y Z")
    t, u, A, B, D, bl, cl, wl, xl, Y, Z = ring.gens
    q = u * t
    d = t**k
    a = A * q**2
    et = B * q**3
    labs = [bl, cl, wl, xl, Y + A * wl / 2, Z + A * xl / 2]
    val = {
        key: ring.cut(g0 * q**i)
        for i, (key, g0) in enumerate(zip(labels, labs, strict=True), 1)
    }
    val.update({J: ring.one, dlt: d, d0: D * q**4})
    sol = ring.solve(T, val, -2, 6 + a + 3 * d / 2, 4 + 2 * a + 3 * d + et)

    def get(R):
        return [ring.ev(k0, sol) for k0 in [R.diff(C), R.diff(M), R.subs({C: 0, M: 0})]]

    (f, g, h), G, R, L = map(get, rows[:4])
    assert sol[r].to_dict()[(0,) * 11] == -2
    inv = ring.inv(g, -4)

    def elim(P):
        u0 = ring.mul(inv, P[1])
        return P[0] - ring.mul(u0, f), P[2] - ring.mul(u0, h)

    K, G0 = elim(G)
    C0, B0 = elim(R)
    P, L0 = elim(L)
    # The scaled fourth row is still multiplied by r.
    U = ring.mul(K, B0) - ring.mul(C0, G0)
    V = ring.mul(K, L0) - ring.mul(P, G0)
    if k == 6:
        assert K == -d - B**2 * q**6 / 2
        print("Small-angle pivot including q^6 verified")
        return
    expected = {
        1: (-6 + 2 * bl * u, -45 * ring.one / 2 + 9 * bl * u),
        3: (2 * bl * u + B * bl * u**4, 9 * bl * u + 4 * B * bl * u**4),
        4: (B * bl * u**4 - B * Y * u**8, 4 * B * bl * u**4 - 4 * B * Y * u**8),
    }
    lhs, rhs = expected[k]
    assert U == -2 * t**n * lhs and V == t**n * rhs
    assert all(idx[0] > k for idx, _ in (K + d).terms())
    print("Balance", k, "order", n, "verified before dividing by scaled r")


def large_fixed(T, rows):
    ring = Truncation(3, "t")
    (e,) = ring.gens
    zero = dict.fromkeys([*labels, C, M, d0], 0)
    sol = ring.solve(
        T, {J: ring.one, dlt: e, d0: ring.one * 0}, -2, 6 + 3 * e / 2, 4 + 3 * e
    )

    def mat(row):
        return [
            ring.ev(p, sol)
            for p in [row.diff(C), row.diff(M), row.xreplace(zero)]
            + [row.diff(k).xreplace(zero) for k in labels]
        ]

    F, G, Q, L, N = map(mat, rows)
    mul = ring.mul

    def det(f, g):
        return mul(f[0], g[1]) - mul(f[1], g[0])

    K = det(F, G)
    assert K.to_dict()[(1,)] == -4
    expected = [
        [(2, -12), (1, 4), (1, 10), (1, -2), (1, -2), (0, -4), (0, -2)],
        [
            (2, s.Rational(45, 2)),
            (1, -9),
            (1, -18),
            (1, s.Rational(21, 4)),
            (1, s.Rational(9, 2)),
            (0, 9),
        ],
        [(1, 3), (0, -2), (0, -4), (0, s.Rational(1, 2)), (0, 1), (-1, 2)],
    ]
    for vector, terms in zip((Q, L, N), expected, strict=True):
        for i, (k, m) in enumerate(terms, 2):
            z0 = (
                mul(K, vector[i])
                - mul(det(vector, G), F[i])
                - mul(det(F, vector), G[i])
            )
            assert all(deg[0] >= k + 1 for deg, val in z0.terms()), (i, k, m, z0)
            assert z0.to_dict()[(k + 1,)] == -4 * fmpq(str(m))
    print("Restored fourth, second and n rows at large fixed sections verified")
    # First root and bounded pair. Set u=b*t*p and v=c*t^2.
    assert s.Rational(45, 2) - 9 * 3 == -s.Rational(9, 2)
    assert s.Rational(45, 2) - 18 * s.Rational(6, 5) == s.Rational(9, 10)
    assert -s.Rational(45, 2) + 9 * 3 == s.Rational(9, 2)
    assert 9 + 4 * (-2) == 1
    print("Signed endpoint values -9/2, 9/10, 9/2, 1 verified")


def zero_crossing():
    a, h, d, b0, c0, w0, q = s.symbols("a h D b c w q")
    F = b0 * a + c0 + 3 * a * a / 2
    x0 = s.Symbol("x0")
    T = w0 + q * (b0 + 3 * a)
    old = q * (b0 * (a**2 - q / 4) + 2 * c0 * a) + T * (a**2 + q / 2)
    simplified = 2 * a * x0 - w0 * a**2 + q * (w0 + T) / 4
    assert (
        s.expand(old - simplified - 2 * a * (a * w0 + q * F + 3 * q * q / 8 - x0)) == 0
    )
    assert s.expand(b0 * a * a + 2 * c0 * a + (b0 + 3 * a) * a * a - 2 * a * F) == 0
    assert (
        s.expand(s.discriminant(F + 3 * q / 8, a) - (b0 * b0 - 6 * c0 - 9 * q / 4)) == 0
    )
    assert (
        s.expand((a * w0 + q * F + 3 * q * q / 8).subs(a, -c0 * q / w0)).coeff(q, 1)
        == 0
    )
    L = a**4 + 3 * a * a * q / 2 + q * q / 8
    assert s.expand(L.subs(a, -c0 * q / w0)).coeff(q, 2) == s.Rational(1, 8)
    X, U, a2, a1, A, B = s.symbols("X U a2 a1 A B")
    P = U**4 + A * U**2 + B * U + d
    cube = s.expand(
        (2 * P * P.diff(U) * (4 * X**3 + 2 * a2 * X + a1) + 4 * h * X**3) / 32
    ).coeff(X, 3)
    assert s.expand(cube - P * P.diff(U) / 4 - h / 8) == 0
    assert s.expand(cube).coeff(U, 7) == 1 and s.expand(cube).coeff(U, 6) == 0
    print("Both zero-layer sign tests and free-readout centering correction verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    T, beta, P, rows = weighted_rows()
    raw_shape(T, beta, P)
    rank(T, rows)
    for k, n in [(1, 3), (3, 7), (4, 8), (6, 6)]:
        face(T, rows, k, n)
    large_fixed(T, rows)
    zero_crossing()
    print("PASS")
