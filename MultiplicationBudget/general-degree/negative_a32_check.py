"""Independent A-chart reduction by polynomial arithmetic in l and U."""

from functools import lru_cache
from itertools import combinations

import sympy as sp
from flint import fmpq_mpoly_ctx

ctx = fmpq_mpoly_ctx.get(
    ("j", "g", "f", "W", "d", "A", "b", "c", "h", "x", "y", "z", "k")
)
J, G, F, B, D, A, b, c, h, x, y, r_z, K = ctx.gens()
one = ctx.constant(1)
zero = ctx.constant(0)


def add(*args):
    out = {}
    for coef, P in args:
        for k, u in P.items():
            out[k] = out.get(k, zero) + coef * u
    return {k: v for k, v in out.items() if v}


def prod(a, b):
    tab = {}
    for (i, e), v in a.items():
        for (j, f), w in b.items():
            if e + f < 4:
                k = i + j, e + f
                tab[k] = tab.get(k, zero) + v * w
    return {k: v for k, v in tab.items() if v}


def shift(P, a):
    return {(k + a, e): v for (k, e), v in P.items()}


def coeff(a, n):
    return a.get(divmod(n, 4), zero)


def rows():
    S = {(4, 0): one, (2, 3): 3 * one / 2, (1, 3): b, (0, 3): c}
    R = {(3, 3): h, (2, 3): x, (1, 3): y, (0, 3): r_z}
    e = {(1, 0): one, (0, 1): -F, (0, 2): -D}
    qi = {
        (3, 0): one,
        (2, 1): F,
        (2, 2): D,
        (1, 2): F**2,
        (1, 3): 2 * F * D + 3 * one / 2,
        (0, 3): F**3 + b,
    }
    zj = {
        (2, 0): one,
        (1, 1): 2 * F,
        (1, 2): 2 * D,
        (0, 2): 3 * F**2,
        (0, 3): 6 * F * D + 3 * one / 2,
    }
    assert all(i < 1 for i, k in add((1, S), (-1, prod(e, qi))))
    r2 = add((1, S), (-1, prod(prod(e, e), zj)))
    assert all(i < 2 for i, k in r2)
    assert coeff(r2, 7) == b + 4 * F**3
    zj.pop((0, 2))
    r3 = add(
        (1, S),
        (-1, prod(prod(e, prod(e, e)), {(1, 0): one, (0, 1): 3 * F, (0, 2): 3 * D})),
    )
    T = coeff(r3, 11)
    assert T == 3 * one / 2 + 12 * F * D
    L = -J * T - (K * coeff(r2, 7) + h) / 2
    m = L - 4 * F * A - 4 * D * B
    z0 = L - F * A - D * B
    P = add((K, qi), (J, zj), (1, {(1, 2): A, (1, 1): B, (0, 3): z0}))
    sq = prod(P, P)
    # Divide degree six in l by S of degree four. Since S_3 is zero
    # the quotient only receives one feedback term at degree zero.
    M = shift({k: v for k, v in sq.items() if k[0] >= 4}, -4)
    M = add((1, M), (-3 * K**2 / 2, {(0, 3): one}))
    Delta = add((1, sq), (-1, prod(S, M)), (K, R))
    assert all(i < 4 for i, k in Delta)
    assert coeff(Delta, 15) == 0
    X = add(
        (K, P),
        (G, e),
        (
            1,
            {
                (0, 1): (K**3 * F - coeff(Delta, 13)) / 2,
                (0, 2): (K**3 * D - coeff(Delta, 14)) / 2,
            },
        ),
    )
    phi = add((one / 2, M), (G - K**3 / 8, {(0, 0): one}))
    r = add((K**3, R), (-2 * K**2, prod(S, phi)), (-K, prod(phi, phi)), (1, prod(X, X)))
    assert all(i < 3 or (i, k) == (3, 0) for i, k in r)
    pi = add((1, r), (-coeff(r, 12), qi))
    rp = add((1, pi), (-coeff(pi, 8), zj))
    ps = K * coeff(pi, 8) - J * coeff(r, 12)
    a = K * coeff(rp, 6) - coeff(r, 12) * A
    q = K * coeff(rp, 5) - coeff(r, 12) * B
    w = K * coeff(rp, 3) - coeff(r, 12) * z0 - 3 * F * a - 3 * D * q
    return [
        coeff(pi, 9),
        coeff(pi, 10),
        B * a - A * q,
        coeff(r, 11),
        2 * B * a - m * ps,
        coeff(pi, 7),
        B * w - m * q,
        m,
        ps,
        a,
        q,
        w,
        T,
        L,
    ]


ss = sp.symbols("j g f W d A b c h x y z k")
j, g, f, W, d, a, be, ce, tau, r11, r7, r3, k = ss


def expr(p):
    return sum(
        sp.Rational(str(q)) * sp.prod(s ** int(n) for s, n in zip(ss, e))
        for e, q in p.terms()
    )


def controls():
    physical = list(map(expr, rows()))
    weights = (9, 18, 1, 10, -1, 8, 3, 6, 9, 12, 15, 18, 6)
    for row, degree in zip(
        physical, (34, 32, 51, 30, 51, 33, 52, 9, 42, 41, 43, 42, 0, 9), strict=True
    ):
        degrees = {
            sum(m * w for m, w in zip(exps, weights, strict=True))
            for exps in sp.Poly(row, *ss).monoms()
        }
        assert len(degrees) == 1 and degrees == {degree}, (row, degree, degrees)
    out = [p.subs(k, 1) for p in physical]
    M = 2 * g - 2 * j**2 - 1
    r = j * (4 * j**2 + 3) / M
    v = (6 * j**2 + sp.Rational(3, 2) - r * r) / M

    def reduce(x):
        return sp.cancel(x.subs({W: r * f, a: r * d + f**2 * v}))

    assert reduce(out[0]) == reduce(out[1]) == 0
    curve = sp.cancel(2 * M**3 * reduce(out[2] / f**3))
    reduced = []
    for i in (3, 4, 5, 6):
        tmp = reduce(out[i] / (f if i == 6 else 1))
        pol = sp.Poly(tmp, f, d, be, ce, tau, r11, r7, r3)
        col = [f**3, f * d, 1, be, ce, tau, r11, r7, r3]
        assert all(
            k in [sp.Poly(c0, *pol.gens).monoms()[0] for c0 in col]
            for k in pol.monoms()
        )
        reduced.append([sp.factor(pol.coeff_monomial(e)) for e in col])
    return out, curve, sp.Matrix(reduced)


def poly(e):
    return sp.Poly(e, g, j, domain="QQ")


def clear(M):
    ds = [(2 * g - 2 * j**2 - 1) ** e for e in (4, 4, 4, 5)]
    return [
        [poly(sp.cancel(d * val)) for val in row]
        for d, row in zip(ds, M.tolist(), strict=True)
    ], list(map(poly, ds))


def det(B, rows, col=2):
    a, b = rows[:2]
    p = B[a][0] * B[b][1] - B[a][1] * B[b][0]
    if len(rows) == 2:
        return p
    c = rows[2]
    return (
        p * B[c][col]
        + (B[b][0] * B[c][1] - B[b][1] * B[c][0]) * B[a][col]
        + (B[c][0] * B[a][1] - B[c][1] * B[a][0]) * B[b][col]
    )


def rankcheck(F, B):
    for r in (2, 3):
        z = None
        for rows in combinations(range(r + 1), r):
            w = F.resultant(det(B, rows))
            z = w if z is None else z.gcd(w)
        a, b = (16, 3) if r == 2 else (26, 7)
        expected = j**a * (4 * j * j + 3) ** a * (32 * j**4 + 30 * j * j + 1) ** b
        assert z.monic() == sp.Poly(expected, j, domain="QQ").monic()
        print("rank", r, sp.factor(z.monic().as_expr()), flush=True)


def leads(F, inv):
    def norm(Q):
        if not Q:
            return None, None
        terms = Q.terms()
        sign = -1 if inv else 1
        n = min(sign * k for (h, k), c in terms)
        return n, [(h, sign * k - n, c) for (h, k), c in terms]

    def mult(a, b):
        return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(12)]

    def eval0(terms, y):
        powers = [[1] + [0] * 11]
        out = [0] * 12
        for h, k, c in terms:
            while len(powers) <= h:
                powers.append(mult(y, powers[-1]))
            for i in range(12 - k):
                out[i + k] += c * powers[h][i]
        return out

    _, cnt = norm(F)
    y = [-int(inv)] + [0] * 11
    d = sum(c * h * y[0] ** (h - 1) for h, k, c in cnt if not k and h)
    assert d
    for k in range(1, 12):
        y[k] = -eval0(cnt, y)[k] / d
    assert eval0(cnt, y) == [0] * 12
    print("endpoint", int(inv), "g", y[:7], flush=True)

    def order(A):
        n, p = norm(A)
        for i, x in enumerate(eval0(p, y)):
            if x:
                return n + i, x
        raise ValueError("increase expansion length")

    def term(a, b):
        if not a:
            return 1000, 0
        n, u = order(a)
        m, v = order(b)
        return n - m, u / v

    return term


def asymptotic(F, B, den, inv):
    term = leads(F, inv)
    D = det(B, [0, 1])
    assert term(D, den[0] * den[1]) == ((-4, 36) if inv else (0, -sp.Rational(3, 2)))
    return [
        [term(det(B, [0, 1, i], k), D * den[i]) for k in range(2, 9)] for i in (2, 3)
    ]


def guard_checks(out, F):
    s = j**2
    X = sp.Symbol("X")
    M = 2 * g - 2 * s - 1
    r = j * (4 * s + 3) / M
    nu = (6 * s + sp.Rational(3, 2) - r * r) / M
    lam = (8 * X**3 + 6 * X**2 + (8 * s * s + 18 * s + 1) * X + 4 * s * s + s) / (
        j * (4 * s + 3)
    )
    P = g**2 - (2 * s + 1) * g - s / 2 + sp.Rational(1, 8)
    assert sp.expand(P - out[8]) == 0
    assert sp.cancel(out[10].subs(W, r * f) / (r * f) - lam.subs(X, -g)) == 0
    assert (
        sp.cancel(
            out[7].subs({a: r * d + nu * f * f, W: r * f})
            - out[13]
            + 8 * r * f * d
            + 4 * nu * f**3
        )
        == 0
    )
    assert sp.cancel(out[4] - 2 * out[2] - 2 * a * out[10] + out[7] * P) == 0
    q = sp.Symbol("s")
    G = sp.Poly(F.as_expr().subs({g: -X}).subs(s, q), X)
    u4, u3, u2, u1, u0 = G.all_coeffs()
    assert all(
        w > 0 for w in sp.Poly((3 * u3 * u1 - u2**2).subs(q, q + 3), q).all_coeffs()
    )
    assert all(
        w > 0
        for w in sp.Poly(
            (u2.subs(q, 3 * q / (1 + q)) * (1 + q) ** 3).cancel(), q
        ).all_coeffs()
    )
    assert all(w > 0 for w in sp.Poly(u4, q).all_coeffs() + sp.Poly(u3, q).all_coeffs())
    assert all(w >= 0 for w in sp.Poly(-u0, q).all_coeffs()) and u0
    assert (
        sp.expand(G.eval(sp.Rational(1, 4)) + (4 * q + 3) ** 3 * (6 * q - 1) / 8) == 0
    )
    assert all(w > 0 for w in sp.Poly(G.eval(1), q).all_coeffs())
    print("unique negative root and guard identities passed", flush=True)


p, m, w, u, v, z = sp.symbols("p m w u v z")
symbols = [1, p / 2, m / 2, w, u, v, z]


def solve(Q):
    Q = [[(e, sp.sympify(c) * x) for (e, c), x in zip(row, symbols)] for row in Q]

    @lru_cache(None)
    def calc(mask):
        i = mask.bit_count()
        if i == 11:
            return 0, 1, 1
        b = 0 if i < 6 else 1
        pos = i % 6
        best = 100000
        elt = 0
        count = 0
        for k, (e, c) in enumerate(Q[b]):
            j = pos + k
            if not c or j >= 11 or ((mask >> j) & 1):
                continue
            sign = (-1) ** ((mask >> (j + 1)).bit_count())
            ee, cc, nn = calc(mask | (1 << j))
            if ee + e < best:
                best = e + ee
                elt = count = 0
            if ee + e == best:
                count += nn
                elt += sign * c * cc
        return best, elt, count

    x, y, n = calc(0)
    return x, sp.factor(y), n


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    out, F, R = controls()
    print("homogeneous rows, principal pivots and affine reduction passed", flush=True)
    F = poly(F)
    B, den = clear(R)
    rankcheck(F, B)
    guard_checks(out, F)
    x = sp.Symbol("t2")
    r0 = sp.resultant(
        3 * p / 32 - w * x / 16 + v * x**2,
        sp.Rational(3, 16) - m * x / 8 - u * x**2 / 2 - 3 * z * x**3,
        x,
    )
    for inv in (False, True):
        Q = asymptotic(F, B, den, inv)
        order, coeff, count = solve(Q)
        target = -(p**2) * (p * z - m * v) ** 4 / 2 if inv else 3 * r0 * r0 / 16
        assert order == (-19 if inv else 5)
        assert coeff and sp.expand(coeff - target) == 0
        print("order", order, "minimum-weight terms", count, "verified", flush=True)
    print("PASS")


if __name__ == "__main__":
    run()
