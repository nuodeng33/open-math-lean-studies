"""Verification for B-ANGLE-PZERO. SymPy, python-flint, msolve as in B-ANGLE-EVEN."""

from itertools import combinations

import b_angle_escape as esc
import b_angle_even as ev
import b_angle_out as out
import sympy as s
from flint import fmpq
from flint import fmpq_mpoly_ctx as Ctx

prime = 65521


def bounded():
    u, v, w, z, t, d, e, o, m = ev.vars
    a = s.symbols("a")
    # Use a formal homogenizing variable before alpha substitution.
    l = s.symbols("c")
    rep = {m: l, d: l * d, e: l * e}

    def top(f):
        pol = s.expand(f.subs(rep)).coeff(l, 1)
        return s.expand(pol)

    G = [ev.F[i] if i in (1, 4) else top(ev.F[i].subs(o, l * o)) for i in range(7)]
    assert top(ev.M[9].subs(o, l * o)) == -2 * o - 4
    mL = top((ev.M[13] - 3 * ev.M[11] + (m - 3) * ev.M[10]).subs(o, l * o))
    assert top(ev.o0) == 18
    alpha = mL.subs(o, -2) / 20
    # Rebuild W5,W6 with independent alpha from the old exact division.
    oldo = 22 - 2 * m - 20 * a
    c6, c5 = ev.C6, top(ev.C5)
    w6 = s.expand(ev.W6.subs(o, oldo))
    assert not w6.has(m)
    w5 = top(ev.W5.subs(o, oldo))
    # top(W5) above already imposes theta=-2 and finite alpha.
    assert s.expand(c5) == 6 * u - 3 * d + 3
    assert s.expand(w6).coeff(a, 3) == 8 and s.expand(w5).coeff(a, 3) == 0
    m5 = s.expand((c6 * w5 - c5 * w6).subs(a, alpha))
    ev.unit([f.subs(o, -2) for f in G] + [m5], (u, v, d, w, z, e, t))
    ev.unit([f.subs({o: 18, d: 2 * u + 1}) for f in G], (u, v, w, z, e, t))
    g = G[0].subs({t: 0, o: -2})
    var = [d, w, z, e, u, v]
    eq = [g] + [g.diff(i) for i in var]
    for p in [None, prime]:
        assert list(s.groebner(eq, *var, order="grevlex", modulus=p)) == [1]
    print("affine and finite poles PASS", flush=True)


def first():
    u, v, w, z, t = out.u, out.v, out.w, out.s, out.t
    U, R = out.U, out.R
    Q0 = out.Q
    J = s.expand(
        3 * Q0[15]
        + v * Q0[12]
        + 8 * sum(i * out.Pe[i] * Q0[15 - i] for i in range(2, 7)) / 15
    )
    l, j = s.symbols("l j")
    U, R, J = [
        s.expand(s.cancel(f.subs(z, l * v) / v)).subs(v**2, j) for f in [U, R, J]
    ]
    K = s.expand((J + 2 * u * R + w * U) / j)
    assert (
        K
        == -(l**3) / 3
        + 3 * l**2 * u
        - 6 * l * u**2
        + 3 * l * w
        + t
        + 10 * u**3 / 3
        - 4 * u * w
        - 2 * j / 5
    )
    M0, g0 = s.linear_eq_to_matrix([U, R], (j, t))
    delta = s.factor(M0.det())
    N, T = [s.factor(i) for i in M0.adjugate() * g0]
    f = s.cancel(K.subs({j: N / delta, t: T / delta}) * delta)
    f1 = f.subs(u, 1)

    def unit(forms, variables):
        for p in [None, prime]:
            assert list(
                s.groebner(
                    [s.Poly(e, *variables).clear_denoms()[1].as_expr() for e in forms],
                    *variables,
                    order="grevlex",
                    modulus=p,
                )
            ) == [1]

    unit([f1, f1.diff(l), f1.diff(w)], (w, l))
    f0 = f.subs({u: 0, l: 1})
    unit([f0, f0.diff(w)], (w,))
    unit([e.subs({u: 0, l: 1}) for e in [delta, N]], (w,))
    assert f.subs({u: 0, l: 0}) != 0 and N.subs({u: 0, l: 0}) == -18 * w**3
    rank = s.Matrix([delta, N]).jacobian([w, l]).det()
    lin = s.expand(U.diff(t) * K.diff(j) - U.diff(j) * K.diff(t))
    for pol in [rank, U.diff(t), lin]:
        unit([e.subs(u, 1) for e in [delta, N, T, pol]], (w, l))
    assert J.subs({u: 0, l: 0, w: 0, t: 2 * j / 3}) == 4 * j**2 / 15
    print("odd chart PASS", flush=True)


u, w, t, x, r, y, j, H, Q, K, V = s.symbols("u w t x r y j H Q K V")
X = s.Matrix([x, r])
Y = s.Matrix([y, j])
M = s.Matrix(
    [
        [
            2 * (-3 * t * w + 6 * t * u**2 + 6 * w**2 * u - 10 * w * u**3 + 3 * u**5),
            -6 * t * u - 3 * w**2 + 12 * w * u**2 - 5 * u**4,
        ],
        [
            -6 * t * u - 3 * w**2 + 12 * w * u**2 - 5 * u**4,
            2 * (t - 3 * w * u + 2 * u**3),
        ],
    ]
)
g = s.Matrix(
    [
        4 * t * u**3 + w**3 - 5 * w * u**4 + 2 * u**6,
        -3 * t * u**2 + 4 * w * u**3 - 2 * u**5,
    ]
)
hp = (
    (3 * w * u**2 - 2 * u**4) * t
    + w**3 * u
    - 4 * w**2 * u**3
    + 3 * w * u**5
    - 4 * u**7 / 7
)
L = t**2 + (4 * u**3 - 6 * w * u) * t - w**3 + 6 * w**2 * u**2 - 5 * w * u**4 + u**6
C = (
    -(r**3) / 3
    + 3 * r**2 * u * x
    - 6 * r * u**2 * x**2
    + 3 * r * x**2 * w
    + t * x**3
    + 10 * u**3 * x**3 / 3
    - 4 * u * x**3 * w
)
psi = (
    t**2 / 256
    + 3 * t * r / 32
    + t * x**3
    + 3 * t * x * w / 32
    - 9 * t * x / 8
    + 7 * t * w / 128
    - 7 * t / 16
    - r**3 / 3
    + 3 * r**2 * x
    + 3 * r**2 / 2
    + 3 * r * x**2 * w
    - 6 * r * x**2
    - 4 * r * x
    + 3 * r * w**2 / 64
    - 9 * r * w / 8
    - 19 * r / 64
    - 4 * x**3 * w
    + 10 * x**3 / 3
    - 3 * x**2 * w**2 / 2
    + 5 * x**2 / 2
    - 9 * x * w**2 / 8
    + 45 * x * w / 16
    - x / 32
    - 5 * w**3 / 768
    - 3 * w**2 / 32
    + 205 * w / 256
    - s.Rational(51, 256)
)
psi = s.expand(
    u**6 * psi.subs({x: x / u, w: w / u**2, t: t / u**3, r: r / u**2}) - L / 256
)
R0 = 2 * t * u**4 - 2 * w * u**5 + 6 * u**7 / 7

F0 = -8 * V**3 + 20 * V**2 * u - 18 * V * u**2 + 5 * u**3
phi = Q * (R0 + g.dot(X)) + (M * X + g).dot(Y) + K * psi


def angular():
    assert (
        s.expand(
            psi.subs(u, 1)
            + L.subs(u, 1) / 256
            - esc.p_axis()[0].subs({esc.z: w, esc.b: t})
        )
        == 0
    )
    assert s.expand(psi.subs({x: V * x, r: V * r})).coeff(V, 3) == C
    print("angular coefficients PASS", flush=True)


bigphi = H * (hp + V * L) + Q * g.dot(X) + X.dot(M * Y) + K * C
F0 = -8 * V**3 + 20 * V**2 * u - 18 * V * u**2 + 5 * u**3
Q8 = 6 * x * y + H * (6 * V * u - 3 * u**2 - 2 * V**2)
M5 = Q * x * F0 + 2 * V * (x * j - r * y) - 3 * K * x**3
bigrows = [*(M * X)] + [s.diff(bigphi, i) for i in (x, r, u, w, t)]


def big():
    for ua, xa in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        sub = {u: ua, x: xa}
        if ua == 0:
            sub[w] = 1
        if xa == 0:
            sub[r] = 1
        eqs = [p.subs(sub) for p in bigrows + [Q8, M5]]
        eq0 = [e0.subs(H, 0) for e0 in eqs[:7]]
        B = s.linear_eq_to_matrix(eq0[2:], (Q, K, y, j))[0]
        var = [i for i in [w, r, t] if i not in sub]
        G = s.groebner(
            eq0[:2]
            + [
                s.expand(B.extract([j for j in range(5) if j != i], range(4)).det())
                for i in range(5)
            ],
            *var,
            order="grevlex",
        )
        assert list(G) == [1]
        var0 = [i for i in [K, y, j, w, r, t] if i not in sub]
        for idx, ii in enumerate([K, y, j]):
            more = {q0: 0 for q0 in [Q, K, y, j][: idx + 1]}
            more[ii] = 1
            ev.unit(
                [e0.subs(more) for e0 in eq0], [q0 for q0 in var0 if q0 not in more]
            )
        fixed = {H: 1}
        if ua == xa == 1:
            fixed[r] = 3
        var = [i for i in [Q, K, y, j, w, r, t, V] if i not in sub and i not in fixed]
        assert list(
            s.groebner([e0.subs(fixed) for e0 in eqs], *var, order="grevlex")
        ) == [1]
    print("large transverse charts PASS", flush=True)


def extra():
    eqs = [p.subs({x: 1, u: 1}) for p in bigrows + [Q8, M5]]
    B = s.linear_eq_to_matrix(eqs[2:], (Q, K, y, j, H))[0]
    ctx = Ctx.get(tuple("wrtV"))
    W, R, _T, A = ctx.gens()

    def conv(expr):
        return ctx.from_dict(
            {a0: fmpq(str(b0)) for a0, b0 in s.Poly(expr, w, r, t, V).terms()}
        )

    def det(B):
        if len(B) == 1:
            return B[0][0]
        return sum(
            (-1) ** i * v0 * det([row[:i] + row[i + 1 :] for row in B[1:]])
            for i, v0 in enumerate(B[0])
            if v0
        )

    b = [[conv(q) for q in row] for row in B.tolist()]
    eq = [conv(q) for q in eqs[:2]]
    dets = [det([b[i] for i in ix]) for ix in combinations(range(7), 5)]

    T0 = -eq[1].compose(W, R, 0 * W, A)
    D = eq[1].derivative(2)

    def sub(f):
        n = f.degrees()[2]
        return sum(
            a * W**i * R**j * A**l * T0**k * D ** (n - k)
            for (i, j, k, l), a in f.to_dict().items()
        )

    F = sub(eq[0])
    print("F", F.factor(), flush=True)
    gs = [sub(f0) for f0 in dets if f0]

    def red(p0):
        return p0 % F

    gs = [red(g) for g in gs]

    def ktrim(f0):
        while f0 and not f0 % D:
            f0 = f0 // D
        return f0

    def gb(G):
        g = None
        for f0 in G:
            z = ktrim(f0.resultant(F, 0))
            g = z if not g else g.gcd(z)
            print("GCD", g.degrees(), flush=True)
            if g and g.is_constant():
                break
        assert g.is_constant()

    gb([red(gs[0].resultant(g, 3)) for g in gs[1:6]])


def small():
    for ph in [phi, phi + 10 * K * L / 256]:
        rows = [ph.diff(i) for i in [y, j, x, r, u, w, t]]
        for sub in [{u: 1, Q: 0}, {u: 0, w: 1, Q: 0}]:
            var = [i for i in [y, j, x, r, w, t] if i not in sub]
            for idx, ii in enumerate([K, y, j]):
                more = {q0: 0 for q0 in [K, y, j][:idx]}
                more[ii] = 1
                ev.unit(
                    [e0.subs(sub).subs(more) for e0 in rows],
                    [q0 for q0 in var if q0 not in more],
                )
        forms = [i.subs({u: 0, w: 1}) for i in rows]
        B = s.linear_eq_to_matrix(forms[2:], (Q, K, y, j))[0]
        eqs = forms[:2] + [
            s.expand(
                B.extract([i for i in range(5) if i != h], range(4)).det(
                    method="domain-ge"
                )
            )
            for h in range(5)
        ]
        assert list(s.groebner(eqs, x, r, t, order="grevlex")) == [1]
    print("flat small charts PASS", flush=True)


def singular():
    f = (3 * w**3 - 6 * w**2 + 9 * w - 4) * (
        12 * w**6 - 48 * w**5 + 95 * w**4 - 104 * w**3 + 78 * w**2 - 36 * w + 7
    )
    M0 = M.subs(u, 1)
    g0 = g.subs(u, 1)
    D = M0.det()
    E = list(M0.adjugate() * g0)
    T, F = list(s.groebner([D, *E], t, w, order="lex"))
    assert s.expand(F - f) == 0
    tt = s.solve(T, t)[0]

    def red(z):
        return s.rem(s.expand(z), F, w)

    m22 = red(M0[1, 1].subs(t, tt))
    inv = s.invert(m22, F, w)
    rr = red(-inv * (M0[0, 1] * x + g0[1]).subs(t, tt))
    redmat = lambda p0: red(p0.subs(u, 1).subs(r, rr).subs(t, tt))
    for ph in [phi, phi + K * 10 * L / 256]:
        mat = s.linear_eq_to_matrix(
            [s.diff(ph, z) for z in [u, w, t, x, r]], (Q, K, y, j)
        )[0].applyfunc(redmat)

        def det(Mat):
            if len(Mat) == 1:
                return Mat[0][0]
            return red(
                sum(
                    (-1) ** k * v * det([a[:k] + a[k + 1 :] for a in Mat[1:]])
                    for k, v in enumerate(Mat[0])
                    if v
                )
            )

        minors = [
            det(mat.extract([j for j in range(5) if j != i], range(4)).tolist())
            for i in range(5)
        ]
        G = s.groebner([F, *minors], x, w, order="grevlex")
        assert list(G) == [1]


def finite(infty):
    M1 = M.subs(u, 1)
    ctx = Ctx.get(("w", "t"))
    W, T = ctx.gens()

    def conv(p):
        return ctx.from_dict({k0: fmpq(str(z)) for k0, z in s.Poly(p, w, t).terms()})

    D = conv(M1.det())
    J, L0 = [conv(i) for i in -(M1.adjugate() * g.subs(u, 1))]

    def cramer(f, n):
        return sum(
            conv(k0) * J**i * L0**j * D ** (n - i - j)
            for (i, j), k0 in s.Poly(f.subs(u, 1), x, r).terms()
        )

    PS = 256 * psi + (10 * L if infty else 0)
    F0 = cramer(R0 + g.dot(X), 1)
    F1 = cramer(PS, 3)

    def derivative(f, n, i):
        return D * f.derivative(i) - n * D.derivative(i) * f

    A = [F0 * 7 * D] + [derivative(F0, 1, i) for i in range(2)]
    B = [F1 * 6 * D] + [derivative(F1, 3, i) for i in range(2)]

    def trim(z):
        while z and not z % D:
            z = z // D
        return z

    eq = [trim(A[i] * B[j] - A[j] * B[i]) for i, j in combinations(range(3), 2)]
    h1, h2 = [cramer(f, 2) for f in M1.adjugate() * s.Matrix([PS.diff(x), PS.diff(r)])]

    # d=0 chart => A=0, excludes unless singular.
    def gcdres(ls, i):
        return ls[0].resultant(ls[1], i).gcd(ls[0].resultant(ls[2], i))

    print("A", [(h.degrees(), m) for h, m in gcdres(A, 1).factor()[1]], flush=True)
    # W ratio solve A[0]Q D² +B[0]d=0 => Q/d=-B/A D²
    # 20V D⁴A=20D⁴A+24J D³A+6J h1 A+6 B J²
    g0 = 20 * D**4 * A[0]
    v0 = g0 + 24 * J * D**3 * A[0] + 6 * J * h1 * A[0] + 6 * B[0] * J**2
    # (F0+2 V r) h1 - 2 V x h2 + x A +4 F(x,r)
    # A=336V²-456V-768x²-24w+216
    # F=F0+(-4V²-6V+6w+6)x+2Vr
    Fnum = -8 * v0**3 + 20 * v0**2 * g0 - 18 * v0 * g0**2 + 5 * g0**3
    Anum = (
        336 * v0**2 - 456 * v0 * g0 + (-24 * W + 216) * g0**2
    ) * D**2 - 768 * J**2 * g0**2
    F = (
        Fnum * D
        + (-4 * v0**2 - 6 * v0 * g0 + (6 * W + 6) * g0**2) * J * g0
        + 2 * v0 * L0 * g0**2
    )
    p = trim(
        (Fnum * D + 2 * v0 * L0 * g0**2) * h1
        - 2 * v0 * J * g0**2 * h2
        + J * Anum * g0 * D
        + 4 * F * D**3
    )
    if infty:
        p = trim(h1 + 4 * D**3)
    print("begin", infty, p.degrees(), flush=True)
    for i in [1]:
        h = gcdres(eq, i)
        print("eq", [(k0.degrees(), m) for k0, m in h.factor()[1]], flush=True)
        h = h.gcd(eq[0].resultant(p, i))
        print("res", [(str(k0)[:120], m) for k0, m in h.factor()[1]], flush=True)
        f = (3 * w**3 - 6 * w**2 + 9 * w - 4) * (
            12 * w**6 - 48 * w**5 + 95 * w**4 - 104 * w**3 + 78 * w**2 - 36 * w + 7
        )
        assert h and (conv(f) ** 24) % h == 0 and not (conv(f) ** 24) % gcdres(A, i)

        def sym(z):
            return sum(
                s.Rational(str(a)) * w**k * t**l for (k, l), a in z.to_dict().items()
            )

        for ee in [eq, A]:
            for mod0 in [
                3 * w**3 - 6 * w**2 + 9 * w - 4,
                12 * w**6 - 48 * w**5 + 95 * w**4 - 104 * w**3 + 78 * w**2 - 36 * w + 7,
            ]:
                M0 = conv(mod0)

                def reduce(g, h, mod0=mod0, M0=M0):
                    while g and g.degrees()[1] >= h.degrees()[1]:

                        def lc(z):
                            return sum(
                                a * W**k
                                for (k, j), a in z.to_dict().items()
                                if j == z.degrees()[1]
                            )

                        inv = s.invert(sym(lc(h)), mod0, w)
                        fac = ctx.from_dict(
                            {(k, 0): fmpq(str(a)) for (k,), a in s.Poly(inv, w).terms()}
                        )
                        g = (
                            g - lc(g) * fac * h * T ** (g.degrees()[1] - h.degrees()[1])
                        ) % M0
                    return g

                gG, h = ee[0] % M0, ee[1] % M0
                while h:
                    gG, h = h, reduce(gG, h)
                print("gcd", gG.degrees(), flush=True)
                assert not reduce((D ** gG.degrees()[1]) % M0, gG)


def pole():
    pf = phi + H * hp
    R = s.solve(pf.diff(j, t), r)[0]
    J = s.solve(pf.diff(r, t), j)[0]
    sub0 = {t: 0, r: R, j: J}
    gc = s.expand(pf.diff(t).subs(sub0))
    W = s.expand(pf.diff(w).subs(sub0))
    p = s.expand(H * W - s.Rational(10, 256) * K * gc)
    V6 = -18 * u**2 - 6 * u * x + 2 * r
    V5 = -18 * Q * u**2 - 6 * u * y + 2 * j - K * s.Rational(456, 256) * u
    F6 = (2 * H * (pf.diff(y) + 3 * u * pf.diff(j)) - gc * V6).subs(sub0)
    F5 = (
        2 * H * (pf.diff(x) + 3 * u * pf.diff(r) + s.Rational(3, 8) * K * pf.diff(j))
        - gc * V5
    ).subs(sub0)
    m5 = s.expand(x * F5 - (y - K / 64) * F6)
    eq = [p] + [gc.diff(z) for z in [u, w, x, y]]
    for ua in [0, 1]:
        for h0, k0 in [(1, K), (0, 1), (0, 0)]:
            so = {u: ua, H: h0, K: k0}
            if not ua:
                so[w] = 1
            if not h0 and not k0:
                so[Q] = 1
            G = s.groebner(
                [f.subs(so) for f in eq + ([m5] if h0 and ua else [])],
                Q,
                K,
                w,
                x,
                y,
                order="grevlex",
            )
            if h0 == 0 and k0 == 1:
                ev.unit(
                    [f.subs(so).subs(Q, 0) for f in eq],
                    [i for i in [w, x, y] if i not in so],
                )
            if ua or not h0 and k0 == 1:
                assert list(G) == [1]
            else:
                assert set(G) == ({K, x, y} if h0 else {x, y})
    bg = bigphi.subs(V, 0)
    rv = s.solve(bg.diff(j, t), r)[0]
    jv = s.solve(bg.diff(r, t), j)[0]
    rb = {r: rv, j: jv, t: 0}
    sub = {
        u: 1,
        x: 1,
        w: -1,
        H: 1,
        Q: -s.Rational(4, 3),
        K: -s.Rational(20, 9),
        y: s.Rational(1, 2),
    }
    assert bg.diff(w).subs(rb).subs(sub) == -s.Rational(49, 9)
    assert bg.diff(t).subs(rb).subs(sub) == -s.Rational(5, 9)
    print("constant poles PASS", flush=True)


def support():
    def monom(cap, weight):
        if not weight:
            yield ()
            return
        for i in range(cap // weight[0] + 1):
            for v in monom(cap - i * weight[0], weight[1:]):
                yield (i, *v)

    weights = (4, 6, 7, 8, 10, 11, 12, 9)
    for a in monom(33, weights):
        i = sum(k * l for k, l in zip(a, (1, 1, 1, 2, 2, 2, 3, 1)))
        if i > 6 or 33 - sum(k * l for k, l in zip(a, weights)) == 1:
            continue
        _u, m, n, _w, r, j, t, o = a
        nx = m + r + o
        ny = n + j + o
        power = 2 * (ny // 2)
        for L in [0, 2, 4]:
            beta = max(0, 2 * L - 4)
            for D in [2 * L - 4, 2 + L // 2]:
                val = 4 * (i - 7) + L * (nx - 1) + D * (ny - 1)
                assert val - o * beta - (not t) * beta <= 0
                if t and t < 2 and ny == 1 and val - o * beta == 0 and not o:
                    assert a == (0, 2, 1, 0, 0, 0, 1, 0)
                if t and t < 2 and ny == 0 and val == 0:
                    assert i == 6
        assert ny - 1 <= power
    print("support PASS", flush=True)


if __name__ == "__main__":
    support()
    angular()
    bounded()
    first()
    big()
    extra()
    small()
    singular()
    finite(True)
    finite(False)
    pole()
    print("B-ANGLE-PZERO PASS", flush=True)
