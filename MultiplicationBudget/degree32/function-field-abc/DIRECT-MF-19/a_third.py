"""Third-layer coverage in the two nilpotent charts. Run with assertions on."""

import sympy as s
from flint import fmpq_mpoly_ctx
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def acheck():
    keys = "j g f W d U s10 s6 s2 r14 r10 r6 b c tau r11 r7 r3"
    syms = s.symbols(keys)
    ctx = fmpq_mpoly_ctx.get(tuple(keys.split()))
    J, G, F, W, D2, U, s10, s6, s2, r14, r10, r6, b, c, tau, r11, r7, r3 = ctx.gens()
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
    ]
    j, g, f, w, d, u, *_, b, c, tau, r11, r7, r3 = syms

    def get(poly):
        return sum(
            s.Rational(str(co)) * s.prod(z ** int(i) for z, i in zip(syms, powers))
            for powers, co in poly.terms()
        )

    expr = s.Matrix([get(h0) for h0 in eq])
    sub = {f: 0, w: 0}
    low = expr.xreplace(sub)
    assert low[0] == low[1] == 0
    m0 = -(tau + b + 3 * j) / 2
    o = g**2 - (2 * j**2 + 1) * g - j**2 / 2 + s.Rational(1, 8)
    test = [
        r11 - (tau + b) * j - c - 3 * (j * j + s.Rational(1, 4)) / 2,
        r7 - (tau + b + 3 * j) * g - b * (j * j - s.Rational(1, 4)) - 2 * c * j,
        -m0 * o,
        m0,
        o,
    ]

    assert all(s.expand(a - z) == 0 for a, z in zip(low[4:], test))
    L1 = expr[:2, :].jacobian([f, w]).xreplace(sub)
    L2 = low[2:4, :].jacobian([d, u])
    delta = s.expand(L1.det())
    assert not L2.has(d, u) and not delta.has(d, u)
    assert s.expand(delta - L2.det()) == 0
    assert s.factor(delta.diff(r3)) == -j * (4 * j**2 + 3)
    assert (
        s.expand(
            delta.subs({j: s.Rational(1, 2), tau: 0, b: 0, c: 0, g: 0})
            + (16 * r3 + 3) / 8
        )
        == 0
    )
    print("A: first and second layer determinants agree. Third layer verified.")


t, d, e, c, f, g, q, n, a, v, j, b, r, h, U0 = s.symbols(
    "t d e c f g q n a v j b r h U0"
)
K0 = s.sqrt(3)
K = s.QQ.algebraic_field(K0)
D = t**2 + d * t + e


def horizontal(cols, sub, ring):
    X = s.Matrix(
        [[s.expand(col.subs(sub)).coeff(t, i) for col in cols] for i in range(1, 8)]
    )
    Y = DomainMatrix.from_Matrix(X).convert_to(ring)
    return Y.domain.to_sympy(Y.det())


def ccheck():
    M = t**3 + c * t**2 + f * t + g
    N = q * t**2 + n * t
    V = v * t + j
    Y = D * (M**2 - N**2 + a * D + V) + b * M
    so = {}
    for ii, xx in [(7, c), (6, f), (5, g), (4, a), (3, v), (2, j)]:
        aa = s.expand(Y).coeff(t, ii).subs(so).expand()
        assert aa.diff(xx) in [1, 2]
        so[xx] = s.factor(-aa.subs(xx, 0) / aa.diff(xx))
    M = M.subs(so)
    V = V.subs(so)
    FC = M**2 - N**2 + 2 * so[a] * D + V - 2 * q * D * N
    FM = 2 * D * M + b
    Y3 = s.expand(FC + t * FM)
    assert s.expand(Y3.coeff(t, 4) - (3 * d * d / 4 - q * q)) == 0
    assert s.expand(Y3.coeff(t, 3) - (12 * d * e - 7 * d**3 - 4 * d * q * q) / 8) == 0
    sub = {d: 1, q: K0 / 2, e: s.Rational(5, 6), n: h - K0 / 4}
    u = h**2 - s.Rational(53, 48)
    assert (
        s.expand(
            Y3.subs(sub)
            - 3 * t**6
            - u * t**2
            - (u + s.Rational(19, 12)) * t
            - (3 * b / 2 + 5 * h**2 / 6 - s.Rational(71, 864))
        )
        == 0
    )
    det = horizontal([FC, t * FC, FM, t * FM, t * t * FM, D * N, D], sub, K[h, b])
    assert (
        s.expand(
            det
            + 24
            * K0
            * (
                b * h * h
                - 2 * K0 * b * h / 3
                + 19 * b / 48
                - 14 * h * h / 9
                + 161 * K0 * h / 486
                + s.Rational(35, 36)
            )
        )
        == 0
    )
    assert s.expand(det.subs(b, s.Rational(161, 324)) - 686 * K0 * u / 27) == 0
    assert s.Rational(48, 53) * s.Rational(23, 53) ** 4 < s.Rational(43, 100) ** 4
    print("C: square-root and two horizontal branches verified.")


def bcheck():
    P = t**3 + (q - d / 2) * t**2 + f * t + g
    Q = s.div(t**8, P, t)[0]
    be = -s.expand(P * Q).coeff(t, 2)
    W = s.div(Q, D, t)[0]
    FC = P * W + be + q * (Q - D * P)
    FM = Q + D * P
    Y = s.expand(FC + t * FM)
    assert s.expand(Y.coeff(t, 4) - (3 * d * d / 4 - q * q)) == 0
    assert s.expand(Y.coeff(t, 3) - (12 * d * e - 7 * d**3 - 4 * d * q * q) / 8) == 0
    sub = {d: 1, q: K0 / 2, e: s.Rational(5, 6)}
    Y = s.expand(Y.subs(sub))
    assert s.expand(Y.coeff(t, 2).diff(g) + K0) == 0
    g0 = s.solve(Y.coeff(t, 2) - U0, g)[0]
    f0 = h + s.Rational(1, 3) - K0 / 4
    g0 = s.expand(g0.subs(f, f0))
    Y = s.expand(Y.subs({f: f0, g: g0}))
    Z = Y.coeff(t, 0)
    assert (
        s.expand(
            Y - 3 * t**6 - U0 * t**2 - (3 * h**2 - U0 - s.Rational(7, 48)) * t / 2 - Z
        )
        == 0
    )
    assert (
        s.expand(
            Z
            - (
                (1 - K0) * U0 * h
                + U0 / 3
                - h**3
                + 5 * h**2 / 4
                + (s.Rational(53, 48) - K0) * h
                + s.Rational(143, 1728)
            )
        )
        == 0
    )
    sub.update({f: f0, g: g0})
    det = horizontal([FC, t * FC, FM, t * FM, t * t * FM, Q - D * P, P], sub, K[h, U0])
    for sg in (-1, 1):
        z = Z.xreplace({K0: sg * K0})
        delta = det.xreplace({K0: sg * K0})
        left = z.subs({U0: 0, h: -s.sqrt(7) / 12})
        right = z.subs({U0: 0, h: s.sqrt(7) / 12})
        assert sg * left > 0 and sg * right < 0
        boxes(sg, z, delta)
    dg = det.subs(U0, 0)
    # No singular + branch on this closed interval.
    X = s.symbols("X")
    a = s.Rational(221, 1000)

    def check(lo, hi, depth):
        pp = s.Poly(
            s.cancel((1 + X) ** 5 * dg.subs(h, (lo + hi * X) / (X + 1))),
            X,
            extension=K0,
        )
        if pp.degree() == 5 and all(co > 0 for co in pp.all_coeffs()):
            return 1
        assert depth < 10
        mid = (lo + hi) / 2
        return check(lo, mid, depth + 1) + check(mid, hi, depth + 1)

    print("univariate pieces", check(-a, a, 0))

    # u>0, v=0, z=-u^(3/2)/(2 sqrt(3)).
    H = f + K0 / 4 - s.Rational(1, 3)
    up = 3 * H**2 - s.Rational(7, 48)
    zh = s.expand(Z.subs(U0, up).subs(h, H))
    dp = det.subs(U0, up).subs(h, H)
    F = s.expand(up**3 - 12 * zh**2)
    l, m = s.Rational(4, 5), s.Rational(9, 10)
    assert F.subs(f, l) > 0 > F.subs(f, m)
    assert s.expand(up.subs(f, l)) > 0 and H.subs(f, l) > 0
    assert all(co < 0 for co in s.Poly(s.expand(zh.subs(f, l + X)), X).all_coeffs())
    p = lambda z: s.Poly(z, f, extension=K0)
    assert s.gcd(p(F), p(dp)).is_one and s.gcd(p(F), p(F.diff(f))).is_one
    print("B: endpoint signs, transverse and isolated negative ratios verified.")


from fractions import Fraction as Rat
from math import comb

r = s.symbols("r")


def sg0(a, b):
    if a >= 0 and b >= 0:
        return int(a + b > 0)
    if a <= 0 and b <= 0:
        return -1
    return int((a * a > 3 * b * b) == (a > 0)) * 2 - 1


def bern(poly):
    poly = s.expand(poly)
    t = s.Poly(poly, h, r, extension=K0)
    n, m = t.degree(h), t.degree(r)
    mat = [[0] * (m + 1) for i in range(n + 1)]
    for (i, jj), co in t.terms():
        a0, b0 = s.expand(co).as_coeff_Add()
        b0 = s.cancel(b0 / K0)
        mat[i][jj] = (Rat(a0), Rat(b0))
    for i in range(n + 1):
        for jj in range(m + 1):
            if mat[i][jj] == 0:
                mat[i][jj] = (Rat(0), Rat(0))
    return mat


def one_line(c, x, y):
    n = len(c) - 1
    return [
        sum(
            c[i]
            * sum(
                comb(j, k) * comb(n - j, i - k) * y**k * x ** (i - k)
                for k in range(max(0, j + i - n), min(j, i) + 1)
            )
            / comb(n, i)
            for i in range(n + 1)
        )
        for j in range(n + 1)
    ]


def bound(mat, x, y, u, v):
    rows = []
    for k0 in range(2):
        c = [[z1[k0] for z1 in row] for row in mat]
        w = [one_line(t, u, v) for t in c]
        yy = [one_line(t, x, y) for t in zip(*w)]
        rows.append([p for a in yy for p in a])
    vl = [sg0(a, b) for a, b in zip(*rows)]
    return min(vl) if min(vl) == max(vl) else 0


def boxes(sg1, Zt, det):
    t0 = s.Rational(7, 48) - 3 * h**2
    z0 = Zt.subs(U0, -r * t0)
    delta = det.subs(U0, -r * t0)
    p1 = z0 * z0 - (r * t0) ** 3
    p2 = z0 * z0 - s.Rational(729, 100) * (r * t0) ** 3
    mats = [bern(f0) for f0 in (delta, z0, p1, p2)]

    def ok(x, y, u, v, dep=0):
        if bound(mats[0], x, y, u, v):
            return 1
        a, b, c0 = [bound(mm0, x, y, u, v) for mm0 in mats[1:]]
        if (a < 0 and b > 0 and c0 < 0) if sg1 < 0 else (a > 0 or b < 0 or c0 > 0):
            return 1
        if dep >= 17:
            raise ValueError((x, y, u, v, a, b, c0))
        if 24 * (y - x) > v - u:
            m0 = (x + y) / 2
            return ok(x, m0, u, v, dep + 1) + ok(m0, y, u, v, dep + 1)
        m0 = (u + v) / 2
        return ok(x, y, u, m0, dep + 1) + ok(x, y, m0, v, dep + 1)

    print("boxes", sg1, ok(-Rat(221, 1000), Rat(221, 1000), Rat(16, 25), Rat(1)))


if __name__ == "__main__":
    acheck()
    ccheck()
    bcheck()
