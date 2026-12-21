"""Physical unbounded p-dominant check for B-ANGLE-OUT.
All new algebraic calculations are over the rational numbers.
"""

import b_angle_even as ev
import b_angles as a
import sympy as sp

u, v, w, s, t, d, e, z, L = sp.symbols("u v w s t d e z L")
Pe = [1, 0, u, v, w, s, t]
Q = [1]
for i in range(1, 16):
    Q.append(sp.expand(-sum(Pe[j] * Q[i - j] for j in range(2, min(i, 6) + 1))))
U, R = Q[11], Q[13]
C = (
    -10 * u**3 / 3
    + 6 * u**2 * z
    + 4 * u * w
    - 3 * u * z**2
    + 2 * v**2
    - 3 * w * z
    + z**3 / 3
    - t
)
P = R + z * U + L * C
L0 = sp.solve(P.diff(t), L)[0]
F = [
    sp.expand(f.subs(L, L0))
    for f in [P.diff(i) for i in (u, v, w, s, z)] + [P + 2 * L * C]
]


def non_even():
    A = [sp.cancel(f.subs(v, 0) / s) for f in [F[0], F[2], F[4]]]
    W = sp.solve(A[1], w)[0]
    T = sp.solve(A[0].subs(w, W), t)[0]
    eqs = [sp.factor(P.subs({w: W, t: T, v: 0})) for P in [A[2], F[3]]]
    assert sp.factor(sp.resultant(*eqs, z)) == sp.Rational(3254374400, 2187) * u**12
    assert eqs[0].subs(u, 0) != 0
    s0 = sp.solve(U.diff(t), s)[0]
    t0 = sp.solve(U.diff(s).subs(s, s0), t)[0]
    G = [
        sp.factor(g.subs({s: s0, t: t0}))
        for g in [U.diff(k) for k in [u, v, w]] + [R + 3 * u * U]
    ]
    assert sp.groebner([g.subs(v, 1) for g in G], u, w, order="grevlex").contains(
        sp.Integer(1)
    )
    assert U.subs(s, s0).subs(v, 0) == 0


def oddchart():
    l, j = sp.symbols("l j")
    sub = {s: l * v}
    U, R, T = [
        sp.expand(sp.cancel(f.subs(sub) / v)).subs(v**2, j)
        for f in [Q[11], Q[13], Q[15] + 3 * v * Q[12]]
    ]
    M, g = sp.linear_eq_to_matrix([U, R], (j, t))
    det = sp.factor(M.det())
    N, P = [sp.factor(v0) for v0 in M.adjugate() * g]
    A = sp.factor(sp.cancel(T.subs({j: N / det, t: P / det})))
    f = A.as_numer_denom()[0]
    P8 = (
        54 * l**8
        - 891 * l**7
        + 5013 * l**6
        - 14658 * l**5
        + 24280 * l**4
        - 22757 * l**3
        + 11583 * l**2
        - 3024 * l
        + 324
    )
    f1 = f.subs(u, 1)
    assert sp.degree(f1, w) == 6 and f1.expand().coeff(w, 6) == -108
    assert sp.degree(sp.gcd(P8, P8.diff(l)), l) == 0
    assert sp.degree(sp.gcd(P8, l * (l - 3)), l) == 0
    assert (
        sp.expand(sp.resultant(det.subs(u, 1), N.subs(u, 1), w) + 32 * (l - 3) * P8)
        == 0
    )
    gs = sp.gcd_list([sp.resultant(f1, f1.diff(i), w) for i in [l, w]])
    assert sp.degree(sp.cancel(gs / P8**2), l) == 0
    ss = sp.subresultants(f1, f1.diff(w), w)
    assert sp.degree(ss[-2], w) == 1
    assert sp.degree(sp.gcd(P8, ss[-2].coeff(w, 1)), l) == 0
    w0 = sp.solve(det.subs(u, 1), w)[0]

    def red(g):
        n, d = sp.cancel(g.subs({u: 1, w: w0})).as_numer_denom()
        assert sp.degree(sp.gcd(P8, d), l) == 0
        return sp.rem(n, P8, l)

    for z0 in (f, f.diff(w), N, P):
        assert red(z0) == 0
    assert (
        sp.degree(sp.gcd(P8, red(sp.Matrix([det, N]).jacobian([l, w]).det())), l) == 0
    )
    t0 = sp.solve(U, t)[0]
    K = sp.cancel(T.subs(t, t0).subs({u: 1, w: w0})).as_numer_denom()[0]
    assert sp.degree(sp.gcd(P8, sp.discriminant(K, j)), l) == 0
    assert sp.degree(sp.gcd(P8, K.coeff(j, 2)), l) == 0
    assert P.subs({u: 1, l: 3, w: -1}) != 0
    assert sp.degree(sp.gcd(det.subs({u: 0, l: 1}), N.subs({u: 0, l: 1})), w) == 0
    f0 = f.subs({u: 0, l: 1}).expand()
    assert sp.degree(sp.gcd(f0, f0.diff(w)), w) == 1
    assert f0.subs(w, 0) == 0
    assert sp.expand(f.subs({u: 0, l: 0})) == -108 * w**6
    assert N.subs({u: 0, l: 0}) == -18 * w**3
    assert U.subs({u: 0, l: 0, w: 0}) == R.subs({u: 0, l: 0, w: 0}) == 0
    assert T.diff(t).subs({u: 0, l: 0, w: 0}) == -5 * j
    print("physical parity charts PASS", flush=True)


def cubic():
    z, b, x = a.z, a.b0, a.C
    g = sp.cancel(a.g[0] + x * a.g[1])
    K = -sp.Rational(10, 3) + 6 * x + 4 * z - 3 * z * x + x**3 / 3 - 3 * x**2 - b
    eq = [*(a.M * sp.Matrix([1, x])), K]
    for extra in [g, sp.Matrix(eq).jacobian([z, b, x]).det()]:
        assert sp.groebner([*eq, extra], z, b, x, order="grevlex").contains(
            sp.Integer(1)
        )
    print("cubic competition PASS")


def support():
    A, B, k, l, h = sp.symbols("A B k l h")
    chi = h + A * l + B * k - 2 * k * l
    a = A + k
    b = B + l
    g = chi + A * l + B * k
    Y = [1, 0, A + 2 * a, B + 2 * b, 0, 2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A]
    weights = [4, 6, 8, 10, 12, 7, 11, 9]

    def enum(weights, cap):
        if not weights:
            yield ()
            return
        for i in range(cap // weights[0] + 1):
            for m in enum(weights[1:], cap - i * weights[0]):
                yield (i, *m)

    def allowed(m, shift=False):
        w = 33 - sum(x * y for x, y in zip(m, weights))
        n = sum(m)
        if w > 5:
            return True
        if w in [0, 4]:
            return True
        if w == 1:
            return False
        f0 = [1, 0, -n * a, -n * b, 0, -n * g + n * (n + 1) * a * b]
        f1 = [
            1,
            0,
            (m[5] + m[2] * shift) * k,
            (m[1] + m[2] * shift) * l,
            0,
            (m[1] * m[5] - 2 * m[0] + m[2] * shift * (m[5] + m[1] + m[2] - 1)) * k * l,
        ]
        c = sum(
            Y[i] * f0[j] * f1[w - i - j] for i in range(w + 1) for j in range(w - i + 1)
        )
        return sp.expand(c) != 0

    dirs = [
        (4, i, d, max(12, 2 * i), 0)
        for i in (4, 6, 8)
        for d in (max(4, 2 * i - 8), 4 + i // 2)
    ] + [(0, 0, 1, 0, -1), (0, 0, 0, 1, 0), (0, 0, 0, 0, -1)]
    M = [
        (2, 1, 1, 0, 0),
        (1, 1, 0, 1, 0),
        (1, 0, 1, 1, 0),
        (0, 1, 1, 1, 0),
        (2, 1, 0, 1, 0),
        (2, 0, 1, 1, 0),
        (1, 1, 1, 1, 0),
    ]

    def scale(m):
        u, v, w, s, t, d, e, o = m
        return (2 * (u + 2 * w + s + e), 2 * v + 2 * s + o, 2 * d + 2 * e + o, 2 * t, 0)

    def checks():
        out = [[] for k in M]
        for m in enum(weights, 33):
            if not allowed(m):
                continue
            eps = 2 * (sum(m[5:]) // 2)
            for i, j in enumerate([4, 6, 3, 2, 5, 1, 0]):
                if not m[j]:
                    continue
                mm = tuple(c - int(j == k) for k, c in enumerate(m))
                if i == 0 and mm[4]:
                    continue
                exp = [c - 2 * k for c, k in zip(scale(mm), M[i])]
                exp[-1] = 2 * eps
                bounds = [sum(c * x for c, x in zip(exp, v)) for v in dirs]
                assert max(bounds) <= 0
                if (
                    bounds[-2] == 0
                    and max(bounds[:-3]) == 0
                    and (not eps or bounds[-3] == 0)
                ):
                    out[i].append((mm, eps))
        return out

    for i, rr in enumerate(checks()):
        if i <= 2:
            continue
        for m0, ep in rr:
            if ep:
                assert i == 4 and m0 == (0, 0, 0, 0, 1, 2, 0, 0)
            elif m0[-1]:
                assert m0[4]
    bounds = [
        (2, 1, 0),
        (2, 0, 1),
        (2, 0, 1),
        (2, 0, 1),
        (1, 1, 1),
        (1, 1, 1),
        (1, 1, 1),
    ]
    for ex in enum(weights, 33):
        if not allowed(ex, True):
            continue
        for i, j in enumerate([4, 6, 3, 2, 5, 1, 0]):
            if not ex[j]:
                continue
            mm = tuple(c - int(j == n) for n, c in enumerate(ex))
            if i == 0 and mm[4]:
                continue
            u, v, w, s, t, d, e, o = mm
            if i == 1 and s * t or i == 2 and e * t:
                continue
            W0 = int(i in (1, 2))
            vexp = (u + v + 2 * (1 - W0) * (s + e) + d + o, w + W0 * (s + e), t)
            q = [
                sum((f - g) * j for f, g, j in zip(vexp, bounds[i], dr))
                for dr in [(1, 2, 3), (0, 1, 2), (0, 0, 1)]
            ]
            assert max(q) <= 0
            if q[1] == 0 and i >= 3:
                assert (w, t) in ([(0, 1), (2, 0)] if i == 3 else [(1, 1), (3, 0)])
    print("support cones PASS", flush=True)


def pole():
    o, m = ev.o, ev.m
    sub = {m: 0, s: s - 3 * w, e: e - 3 * w}
    F0 = [sp.expand(f.subs(sub)) for f in ev.F[:7]]
    g = sp.expand((F0[0] - 2 * (o - 22) * t).subs(o, 22))
    fw = sp.expand(F0[3] - 3 * F0[1] - 3 * F0[2])
    f = [g.diff(i) for i in (u, v, d, w, s, e)]
    g0 = 40 * fw.subs({o: 22, t: 0}) + 220 * g
    assert sp.groebner([*f, g0], s, e, u, v, w, d, order="grevlex").contains(
        sp.Integer(1)
    )
    g1 = ev.Fbase[4].diff(t)
    gs = sp.solve(ev.Fbase[1].diff(t), s)[0]
    P = sp.expand(g1.subs(s, gs))
    assert P.diff(w) == 12 * u - 6 * v + 2
    red = sp.Poly(P.subs(v, 2 * u + sp.Rational(1, 3)), u)
    assert red.gcd(red.diff()).degree() == 0
    print("pure t and finite poles PASS", flush=True)


def extra():
    U, R = ev.Fbase[1], ev.Fbase[4]
    P = R + 3 * u * U
    sub = {v: 2 * u, w: -(u**2), s: 15 * u**2, t: 0}
    g = sp.expand(P.diff(t).subs(sub)).coeff(u, 3)
    W = sp.expand((P.diff(w) - 3 * P.diff(s)).subs(sub)).coeff(u, 4)
    assert g == -40 and W == 80
    k = sp.Rational(-40, 3)
    assert (W - 5 * k) * 40 + (g - k) * 220 == 0
    V = sp.Rational(220, 40)
    F = -8 * V**3 + 20 * V**2 - 18 * V + 5 + 3 * V
    assert 8 * F + 3 * k == -6468
    print("new cubic slope PASS", flush=True)


def high_rows():
    s = sp
    A, B, k, l, h, u, v, w, d, _x, _y, Z, O = s.symbols("A B k l h u v w d x y Z O")
    p = A - 2 * k
    q = B - 2 * l
    chi = h + A * l + B * k - 2 * k * l
    a = A + k
    b = B + l
    g = chi + A * l + B * k
    Y28, Y26, Y25 = s.symbols("Y28 Y26 Y25")
    Y = [
        1,
        0,
        A + 2 * a,
        B + 2 * b,
        Y28,
        2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A,
        Y26,
        Y25,
    ]
    P = [1, 0, a, b, u, g, v, d, w, O + k * d + l * (v - 2 * k * u)]

    def div(Y, n):
        out = []
        for i in range(n + 1):
            out.append(
                s.expand(
                    (Y[i] if i < len(Y) else 0)
                    - sum(P[j] * out[i - j] for j in range(1, min(i, len(P) - 1) + 1))
                )
            )
        return out

    M = div(div(Y, 7), 7)
    U = [0, 0, 0, 0, 1, 0, A - k, B - l]
    D = [m - Z * u0 for m, u0 in zip(M, U)]

    def mul(A, B, i):
        return s.expand(
            sum(a * B[i - j] for j, a in enumerate(A) if 0 <= i - j < len(B))
        )

    def G(i):
        return s.expand(-mul(D, P, i) - Z * mul(D, D, i - 4))

    def G1(i):
        return G(i) - G(8) * P[i - 8]

    Z * s.Symbol("e0") + s.Symbol("j0")
    Z * s.Symbol("e1") + s.Symbol("j1")

    def G2(i):
        return s.expand(
            G1(i)
            - (G1(10) + s.Symbol("k0")) * D[i - 10]
            - (G1(11) + s.Symbol("k1")) * D[i - 11]
        )

    W6 = (
        G2(14)
        - A * G1(12)
        + A * ((G1(10) + s.Symbol("k0")) * D[2] + (G1(11) + s.Symbol("k1")) * D[1])
    )
    W5 = (
        G2(15)
        - B * G1(12)
        + B * ((G1(10) + s.Symbol("k0")) * D[2] + (G1(11) + s.Symbol("k1")) * D[1])
    )
    L = [1, 0, k, l]

    def C(i):
        return mul(D, L, i) - P[i]

    C6 = s.expand(C(6) - A * C(4))
    C5 = s.expand(C(7) - B * C(4))
    assert s.expand(W6).coeff(Z, 3) == p
    assert s.expand(W5).coeff(Z, 3) == q
    assert s.expand(W6).coeff(Z, 2).coeff(v) == -1
    assert s.expand(W5).coeff(Z, 2).coeff(d) == -1
    assert s.expand(W6).coeff(d, 2) == 2
    assert s.expand(C6).coeff(v) == s.expand(C5).coeff(d) == -3


def compact_extra():
    u, v, w, s, t, d, _e, o, m = ev.vars
    U, R = ev.F[1], ev.F[4]
    v0 = 2 * u + sp.Rational(1, 3)
    w0 = -u * u + 3 * u + sp.Rational(2, 3)
    s0 = sp.solve(U.diff(t), s)[0].subs({v: v0, w: w0})
    sub = {s: s0, w: w0, v: v0, t: 0, m: 0}
    r0 = 3 * u + 3
    P = sp.expand(R.diff(t).subs(sub))
    K = P / 3
    g = 2 * K
    phi = sp.expand(
        ((R + r0 * U).diff(w) - 3 * (R + r0 * U).diff(s)).subs(sub)
        + K * (4 * u - 3 * r0 - 1 - 15)
    )
    o1 = sp.cancel(-198 - 40 * phi / g)
    proj = sp.cancel(ev.W6.subs({**sub, o: o1}) + 3 * K)
    A = 30 * u * u - 50 * u - 3
    assert sp.expand(P.diff(u) + 4 * A) == 0
    assert sp.degree(sp.gcd(P, A), u) == 0
    for v0 in proj.as_numer_denom():
        assert sp.degree(sp.gcd(A, v0), u) == 0
    H = [
        2 * d * u - d * v + 16 * u**2 + 2 * u * v,
        14 * u**3 - 6 * u * w + 3 * u**2 * v + 3 * v * w,
        3 * d * u**2 + 3 * d * w + 14 * u**3 - 6 * u * w,
        21 * d * u**2
        - 3 * d * w
        + 3 * d * u * v
        + 104 * u**3
        - 48 * u * w
        + 21 * u**2 * v
        - 3 * v * w,
    ]
    assert sp.groebner([f.subs(u, 1) for f in H], d, v, w).contains(sp.Integer(1))
    print("bounded cubic PASS", flush=True)


if __name__ == "__main__":
    compact_extra()
    non_even()
    oddchart()
    cubic()
    support()
    pole()
    extra()
    high_rows()
    print("B p-dominant even escape PASS")
