"""Negative real branch of chart A at degree 32. Run with assertions enabled."""

import sympy as s
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def acontrols(square=False):
    keys = "j g f W d U s10 s6 s2 r14 r10 r6 b c tau r11 r7 r3"
    if square:
        keys += " alpha eta rho"
    syms = s.symbols(keys)
    ctx = fmpq_mpoly_ctx.get(tuple(keys.split()))
    J, G, F, W, D2, U, s10, s6, s2, r14, r10, r6, b, c, tau, r11, r7, r3 = ctx.gens()[
        :18
    ]
    one, zero = ctx.constant(1), ctx.constant(0)

    def vec(dct):
        l = [zero] * 33
        for i, v in dct.items():
            l[i] = v
        return l

    def times(x, y):
        c = vec({})
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    if v and i % 4 + j % 4 < 4:
                        c[i + j] += u * v
        return c

    def linear(*terms):
        return [sum((w * x[i] for w, x in terms), zero) for i in range(33)]

    def quotient(x, y):
        n = max(i for i, v in enumerate(y) if v)
        assert n % 4 == 0 and y[n] == one
        r = x[:]
        q = vec({})
        for i in range(32, n - 1, -1):
            v = q[i - n] = r[i]
            for j in range(n + 1):
                if i % 4 + j % 4 < 4:
                    r[i - n + j] -= v * y[j]
        return q, r

    S = vec({16: one, 11: 3 * one / 2, 10: s10, 7: b, 6: s6, 3: c, 2: s2})
    if square:
        S[8], S[4], S[0] = ctx.gens()[18:]
    R = vec({14: r14, 10: r10, 6: r6, 15: tau, 11: r11, 7: r7, 3: r3})
    e = vec({4: one, 1: -F, 2: -D2})
    D = quotient(S, e)[0]
    Z, r2 = quotient(S, times(e, e))
    Bstar = r2[7]
    T = quotient(S, times(e, times(e, e)))[1][11]
    for i in (0, 1, 2, 4):
        D[i] = Z[i] = zero
    L = -J * T - (Bstar + tau) / 2
    h = L - F * U - D2 * W
    m = L - 4 * F * U - 4 * D2 * W
    P = linear((one, D), (J, Z), (one, vec({6: U, 5: W, 3: h})))
    Q, rem = quotient(times(P, P), S)
    assert not (rem[15] + tau)
    X = linear(
        (one, P),
        (G, e),
        (one, vec({2: (D2 - rem[14] - r14) / 2, 1: (F - rem[13]) / 2})),
    )
    phi = linear((one / 2, Q), (one, vec({0: G - one / 8})))
    rr = linear(
        (one, R), (-2, times(S, phi)), (-1, times(phi, phi)), (one, times(X, X))
    )
    assert not any(rr[13:])
    pi = linear((one, rr), (-rr[12], D))
    pp = pi[8] - J * rr[12]
    a6, a5, a3 = [
        pi[i] - Z[i] * pi[8] - rr[12] * u for i, u in ((6, U), (5, W), (3, h))
    ]
    a3 -= 3 * F * a6 + 3 * D2 * a5
    eq = [
        pi[9],
        W * a3 - m * a5,
        pi[10],
        U * a3 - m * a6,
        rr[11],
        pi[7],
        2 * W * a6 - m * pp,
        m,
        pp,
        a6,
        a5,
        a3,
        T,
        L,
        h,
    ]

    def get(poly):
        return sum(
            s.Rational(str(co)) * s.prod(z ** int(i) for z, i in zip(syms, powers))
            for powers, co in poly.terms()
        )

    return syms, list(map(get, eq))


def build(E, vs):
    j, g, f, W, d, A, *zero, b, c, tau, y1, y2, y3 = vs
    R = 2 * g - 2 * j**2 - 1
    num = 4 * j**3 + 3 * j
    dic = {z: 0 for z in zero}
    E = [p.xreplace(dic).expand() for p in E]
    r = num / R
    v0 = (6 * j * j + s.Rational(3, 2) - r**2) / R
    C, H = s.symbols("C H")

    def scale(p, div=0):
        expand = s.Poly(p, f, d, A, W)
        out = 0
        for (a0, a1, a2, a3), val in expand.terms():
            for k in range(a2 + 1):
                co = val * s.binomial(a2, k) * r ** (a3 + a2 - k) * v0**k
                n1 = a0 + a3 + 2 * k - div
                n2 = a1 + a2 - k
                assert (n1 - n2) % 3 == 0
                out += co * C ** ((n1 - n2) // 3) * H**n2
        return s.cancel(out)

    assert s.cancel(E[0].subs({W: r * f})) == 0
    assert s.cancel(E[2].subs({W: r * f, A: r * d + v0 * f**2})) == 0
    F = s.cancel(2 * R**3 * scale(W * E[9] - A * E[10], 3))
    print("F degree", s.Poly(F, g).degree(), flush=True)
    assert s.Poly(F, j, g, domain="ZZ").total_degree() == 9
    M = []
    for k in [4, 6, 5, 1]:
        pol = scale(E[k], int(k == 1))
        P = s.Poly(pol, C, H, b, c, tau, y1, y2, y3)
        assert P.total_degree() == 1
        row = [P.coeff_monomial(key) for key in [C, H, 1, b, c, tau, y1, y2, y3]]
        M.append(row)
    M = s.Matrix(M)
    guards = [scale(E[i], 1 if i == 10 else 0) for i in (7, 10, 12, 13, 14)]
    return F, M, guards


def cleared(M):
    rows = []
    for row in M.tolist():
        denom = s.lcm([s.denom(v) for v in row])
        rows.append([s.cancel(q * denom) for q in row])
    return s.Matrix(rows)


def det(A, rows):
    return A[rows, : len(rows)].det().expand()


def topoly(e, j, g):
    return s.Poly(e, g, j, domain="QQ")


def gcd_on(F, ps, j, g):
    a = s.Poly(F, g, j, domain="QQ")
    r = None
    for p in ps:
        b = topoly(p, j, g)
        R = a.resultant(b)
        r = R.gcd(r) if r is not None else R
        print(b.total_degree(), R.degree(), r.degree(), flush=True)
    return r.monic().as_expr()


def rational_terms(poly, j, g):
    return [(i, k, Q(int(v.p), int(v.q))) for (i, k), v in s.Poly(poly, j, g).terms()]


def expand(poly, j, g, w, inv):
    a = rational_terms(poly, j, g)
    n = max((i for i, k, c in a), default=0) if inv else 0
    out = P([])
    for i, k, c in a:
        out += (w**k * c).left_shift((n - i) if inv else i)
    return n, out


def leading(poly, j, g, w, inv):
    h, p = expand(poly, j, g, w, inv)
    for i, c in enumerate(p):
        if c:
            assert i < 50
            return i - h, c
    assert not poly
    return None, 0


def branch(F, j, g, inv):
    w = P([-int(inv)])
    for k in range(1, 50):
        n, d = expand(F, j, g, w, inv)
        assert n == 8 * inv
        val = d[k]
        w[k] = val / (64 if inv else 3)
    assert not expand(F, j, g, w, inv)[1].truncate(50)
    return w


def ratio(a, b):
    if not a[1]:
        return ()
    return a[0] - b[0], a[1] / b[1]


def data(M, j, g):
    L = cleared(M)
    K = det(L, [0, 1])
    ds = [s.lcm([s.denom(v) for v in row]) for row in M.tolist()]
    rows = []
    for i in (2, 3):
        rows.append([L[[0, 1, i], [0, 1, k]].det().expand() for k in range(2, 9)])
    return K, ds, rows


def verify():
    vs, E = acontrols()
    j, g, b, tau = vs[0], vs[1], vs[-6], vs[-4]
    F, M, guards = build(E, vs)
    C, H = s.symbols("C H")
    a = j**2
    h = 2 * g - 2 * a - 1
    r = j * (4 * a + 3) / h
    v = (6 * a + s.Rational(3, 2) - r**2) / h
    power = g * g - (2 * a + 1) * g - a / 2 + s.Rational(1, 8)
    assert (E[8] - power).expand() == 0
    assert (M[1, 5] - power / 2).expand() == 0 and M[1, 4] == 0
    assert M[:3, 8] == s.zeros(3, 1)
    assert M[:3, 6:8] == s.Matrix([[1, 0], [0, 0], [0, 1]])
    assert s.cancel(M[3, 8] - r) == 0
    lam = guards[1] / r
    x = -g
    assert (
        s.cancel(
            j * (4 * a + 3) * lam
            - (8 * x**3 + 6 * x**2 + (8 * a**2 + 18 * a + 1) * x + 4 * a**2 + a)
        )
        == 0
    )
    m, _, T, L, c0 = guards
    assert T == 12 * H + s.Rational(3, 2)
    assert s.cancel(L + j * T + (b + 4 * C + tau) / 2) == 0
    assert s.cancel(m - L + 4 * (2 * r * H + v * C)) == 0
    assert s.cancel(c0 - L + 2 * r * H + v * C) == 0
    expected = [
        192 * a + 48,
        -576 * a**2 - 576 * a - 60,
        -64 * a**3 + 240 * a**2 + 96 * a + 24,
        -64 * a**4 - 320 * a**3 - 36 * a**2 + 66 * a - 3,
        -64 * a**4 - 176 * a**3 - 96 * a**2 - 6 * a,
    ]
    assert s.Poly(F, g).all_coeffs() == expected
    assert s.expand(F.subs(g, -1)) == 80 * a**3 + 756 * a**2 + 792 * a + 135
    assert (
        s.cancel(F.subs(g, -s.Rational(1, 4)) + (4 * a + 3) ** 3 * (6 * a - 1) / 8) == 0
    )
    print("curve, incidence coordinates and guards passed")
    L0 = cleared(M)
    rank2 = gcd_on(F, [det(L0, ix) for ix in [[0, 1], [0, 2], [1, 2]]], j, g)
    rank3 = gcd_on(
        F, [det(L0, ix) for ix in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]], j, g
    )
    D = (32 * a * a + 30 * a + 1) / 32
    for y, n, mul in [(rank2, 16, 3), (rank3, 26, 7)]:
        assert s.expand(y - (j * (4 * a + 3) / 4) ** n * D**mul) == 0
    print("rank two and rank three certificates passed")
    K, ds, rows = data(M, j, g)
    assert all(
        s.cancel(den / exp).is_number
        for den, exp in zip(ds, [h**4, h**4, h**4, h**5], strict=True)
    )
    expected = [
        [
            [
                (1, Q(3, 8)),
                (0, Q(3, 16)),
                (1, Q(-1, 2)),
                (0, Q(-1, 16)),
                (1, Q(-3, 2)),
                (0, 1),
                (),
            ],
            [
                (1, Q(3, 16)),
                (2, Q(-15, 4)),
                (1, Q(-1, 4)),
                (2, Q(-3, 4)),
                (1, Q(-1, 2)),
                (),
                (1, -3),
            ],
        ],
        [
            [
                (-1, Q(5, 2)),
                (-2, -1),
                (-1, -2),
                (0, Q(7, 12)),
                (1, Q(1, 2)),
                (0, 1),
                (),
            ],
            [(-3, -2), (-2, Q(-17, 3)), (-3, 2), (-2, Q(1, 3)), (1, -4), (), (-1, -2)],
        ],
    ]
    for inv in (False, True):
        w = branch(F, j, g, inv)
        print("endpoint", int(inv), "g", w.truncate(7))

        def lead(p, w=w, inv=inv):
            return leading(p, j, g, w, inv)

        assert ratio(lead(K), lead(ds[0] * ds[1])) == (
            (-4, 36) if inv else (0, Q(-3, 2))
        )
        for i, row in enumerate(rows):
            values = [ratio(lead(p), lead(ds[i + 2] * K)) for p in row]
            print("row", i, values)
            assert values == expected[inv][i]
    print("PASS")


if __name__ == "__main__":
    verify()
