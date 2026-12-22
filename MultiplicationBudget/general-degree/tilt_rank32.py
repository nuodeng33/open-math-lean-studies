"""Uniform shape, moving pivots and small angles for the degree-32 A equations."""

import sympy as s
from flint import fmpq, fmpq_mpoly_ctx

from negative_a32 import acontrols

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
syms, ez = acontrols(square=True)
j, g, f, W, d, A, *slots, b, c, tau, x, y, z, alpha, eta, rho = syms
E = [p.xreplace({w: 0 for w in slots}).expand() for p in ez]
u, r, v = s.symbols("u r v")
C, M = s.symbols("C M")
solA = u * v + r**2 - 6 * j * j - s.Rational(3, 2)
solB = u * r - 4 * j**3 - (2 * solA + 3) * j
sub = {
    W: r * f,
    A: r * d + v * f**2,
    alpha: solA,
    eta: solB,
    g: u / 2 + solA + j * j + s.Rational(1, 2),
}


def red(p, div=0):
    p = p.xreplace(sub).expand()
    R = s.Poly(p, f, d)
    assert set(R.monoms()).issubset({(div, 0), (3 + div, 0), (1 + div, 1)}), R.monoms()
    return sum(
        i * R.coeff_monomial(m)
        for i, m in zip([1, C, M], [(div, 0), (3 + div, 0), (1 + div, 1)])
    )


assert E[0].xreplace(sub).expand() == 0 and E[2].xreplace(sub).expand() == 0
TT = s.factor((W * E[9] - A * E[10]).xreplace(sub).expand() / f**3)
PB = red(E[8])
beta = red(E[10], 1)
AA = red(E[9] * f)
F, G, P, N, U, Q = [
    red(E[i], div) for i, div in [(4, 0), (5, 0), (6, 0), (7, 0), (11, 0), (1, 1)]
]
assert s.expand(Q - (r * U - N * beta)) == 0
assert s.expand(r * AA - v * C * beta - r * M * beta - TT * C) == 0
K = s.expand(F.diff(C) * G.diff(M) - G.diff(C) * F.diff(M))

J = s.expand(F.diff(C) * Q.diff(M) - Q.diff(C) * F.diff(M))
theta = s.factor(AA.diff(C))
assert s.expand(AA - beta * M - C * theta) == 0
assert s.expand(TT - r * theta + v * beta) == 0
assert F.diff(M) == -2 * u * v and s.expand(P - 2 * r * AA + N * PB) == 0
assert not any(p.has(rho) for p in [F, G, U, N, beta])
assert (F.diff(x), G.diff(y), U.diff(z), N.diff(tau)) == (1, 1, 1, -s.S.Half)
assert not any(p.has(x, y, z) for p in (P, N, PB, beta))
assert not F.has(y, z) and not G.has(z)
print("Seven starting rows, three affine columns and order of label pivots checked")


def shape(h, jj, kk, nn, Z):
    return (
        6 * kk * nn**2 * h
        - kk * nn**2 * Z
        - 8 * nn**3 * jj
        + nn**2 * Z**2 / 2
        + 2 * kk * h**4
        + h**3 * (-2 * kk**2 + 12 * nn * jj)
        + h**2 * (kk**2 * Z - kk * Z**2 / 2 - 10 * nn**2 - 6 * nn * jj * Z)
    )


def initial():
    k = alpha + 6 * j**2 + s.Rational(3, 2)
    n = 4 * j**3 + (2 * alpha + 3) * j + eta
    ss = {r: n / u, v: (k - (n / u) ** 2) / u}
    T0 = s.expand(shape(-u, j, k, n, s.S.One))
    assert s.cancel(2 * u**3 * TT.xreplace(ss) - T0) == 0
    bb = s.expand(-u * (u**2 + 4 * j * n + u * k + k / 2 - s.Rational(1, 4)) - n * n)
    assert s.cancel(u * beta.xreplace(ss) - bb) == 0
    pp = s.expand(
        u * u / 4
        - (
            j**4
            + (alpha + s.Rational(3, 2)) * j**2
            + eta * j
            + rho
            + alpha / 4
            + s.Rational(1, 8)
        )
    )
    assert s.cancel(PB.xreplace(ss) - pp) == 0
    axis = {eta: -(4 * j**3 + (2 * alpha + 3) * j), u: -k + s.S.Half}
    assert all(s.expand(p.xreplace(axis)) == 0 for p in [T0, bb])
    # At t=0 at least one norm retains the generic degree in j.
    R = s.resultant(4 * pp, bb, u)
    assert s.degree(R, j) == 10 and R.coeff(j, 10) == -480
    a0 = {eta: 0, alpha: 0, rho: 0}
    rr = R.xreplace(a0)
    rr2 = s.resultant(pp.xreplace(a0), T0.xreplace(a0), u)
    assert s.degree(rr, j) == 10 and s.gcd(rr, rr2) == 1
    print("P* and H beta, projected degree", s.degree(R, j), "and coprime at t=0")
    # At p=0 and t=0 the coefficient of b in the last row is nonzero.
    axis0 = {j: 0, u: -1, r: 0, v: -s.Rational(3, 2), rho: 0}

    R = U - theta / v * N
    assert s.factor(beta.xreplace(axis0)) == 0

    def at(row):
        return row.xreplace(axis0).subs({c: 0, tau: 0, x: 0, y: 0, z: 0})

    xy = s.solve([at(F), at(G)], (C, M), dict=True)[0]
    assert at(P).xreplace(xy).expand().diff(b) == -s.Rational(3, 16)
    print("Endpoint values", at(R).xreplace(xy).expand(), at(P).xreplace(xy).expand())


initial()


def jet_rank():
    gp, cp = K, J

    Y, P, e, t, z, f, l = s.symbols("Y P e t z f l")
    # angular scale t=1/sqrt(2s+alpha), t^2=z
    Kloc = 1 + 4 * P**2 + s.Rational(3, 2) * z
    N = 2 * P + 3 * P * z + e
    Tz = (
        6 * Kloc * N**2 * Y
        - Kloc * N**2 * z
        - 8 * N**3 * P
        + N**2 * z * z / 2
        + 2 * Kloc * Y**4
        + Y**3 * (-2 * Kloc**2 + 12 * N * P)
        + Y**2 * (Kloc**2 * z - Kloc * z * z / 2 - 10 * N**2 - 6 * N * P * z)
    ).expand()

    def trunc(p, n):
        x = s.expand(p)
        return s.Add(
            *(
                z
                for z in s.Add.make_args(x)
                if z.as_powers_dict()[e] + z.as_powers_dict()[l] <= n
            )
        )

    def angular(n=2):

        der = s.factor(Tz.diff(Y).subs({e: 0, z: 0, Y: 1}))
        assert der == 2
        Y1 = s.S.One
        for _ in range(n):
            Y1 = s.factor(trunc(Y1 - Tz.subs({Y: Y1, z: l**2}) / 2, n))
        print("Y", Y1)
        I = trunc(sum((1 - Y1) ** i for i in range(n + 1)), n)
        r1 = trunc(-N.subs(z, l**2) * I, n)
        v1 = trunc((r1**2 - Kloc.subs(z, l**2)) * I, n)

        return Y1, r1, v1

    def normalize(Q, w):
        return s.cancel(Q.xreplace({j: P / t, u: -Y / t**2, r: f / t}) * t**w).expand()

    def app(p, w, pars, n):
        vals = normalize(p, w)
        assert s.denom(vals) == 1 or s.denom(vals).is_number
        pol = s.Poly(vals, t, Y, f, v)
        assert all(k % 2 == 0 for (k, m, a, b), coeff in pol.terms())
        Y0, r0, v0 = pars

        def ex(X, w):
            if not w:
                return s.S.One
            return trunc(ex(X, w - 1) * X, n)

        total = 0
        for (k, m, a, b), coeff in pol.terms():
            if k > n:
                continue
            vv = trunc(l**k * ex(Y0, m) * ex(r0, a), n)
            total += coeff * trunc(vv * ex(v0, b), n)
        return s.collect(s.expand(total), [l, e], func=s.factor)

    assert s.expand(shape(Y, P, Kloc, N, z) - Tz) == 0
    pars = angular()
    k1 = app(gp, 4, pars, 2)
    k2 = app(cp, 6, pars, 1)
    assert (
        s.expand(
            k1 - 4 * e**2 * (8 * P**2 - 3) * (32 * P**4 - 20 * P**2 + 1) + 2 * l**2
        )
        == 0
    )
    assert s.expand(k2 + 4 * P * e) == 0
    print("Scaled minors", k1, k2)


jet_rank()

# Set t=T/j, z0=j^{-2} in the remaining code.
A0, B, D, t, l = s.symbols("A0 B D t l")
V, Y, Z, p, q = s.symbols("V Y Z p q")
z0 = s.symbols("z0")


def normalize(eq, wt):
    changes = {
        j: 1 / l,
        r: r / l,
        u: u / l**2,
        b: b * t / l,
        c: c * t**2 / l**2,
        tau: tau * t**3 / l**3,
        x: x * t**4 / l**4,
        y: (Y + A0 * tau / 2) * t**5 / l**5,
        z: (Z + A0 * x / 2) * t**6 / l**6,
        rho: (V + A0**2 / 4) * t**4 / l**4,
        C: C / l**3,
        M: M / l**2,
    }
    ee = s.expand(l**wt * eq.xreplace(changes))
    E0 = s.Poly(ee, l)
    assert all(d[0] % 2 == 0 for d in E0.monoms())
    return sum(c * z0 ** (d[0] // 2) for d, c in E0.terms()).expand()


gg = [normalize(X, w) for X, w in [(F, 4), (G, 5), (U, 6), (N, 3), (P, 7), (beta, 4)]]
h = 2 + A0 * t * t
n = 2 * h + 3 * z0 + B * t**3
k = 4 + h + s.Rational(3, 2) * z0
T = shape(p, 1, k, n, z0)
ALL = [t, z0, A0, B, V, Y, Z, b, c, tau, x]
ct = fmpq_mpoly_ctx.get([str(g) for g in ALL])

zero = ct.constant(0)
one = ct.constant(1)

D0 = 17
W0 = 4


def trim(x):
    if not hasattr(x, "terms"):
        return ct.constant(x)
    return ct.from_dict({m: c for m, c in x.terms() if m[0] + W0 * m[1] <= D0})


def inv(x):
    c = x[(0,) * len(ALL)]
    assert c
    y = ct.constant(1 / c)
    for _ in range(6):
        y = trim(y * trim(2 - x * y))
    assert trim(y * x) == 1
    return y


def toct(P):
    ps = s.Poly(P, *ALL, domain="QQ")
    return ct.from_dict({k: fmpq(str(vv)) for k, vv in ps.terms()})


def simp(P):
    return s.Add(
        *(
            s.Rational(str(vv)) * s.prod(zz**i for zz, i in zip(ALL, key))
            for key, vv in P.terms()
        )
    )


def calc():
    w = ct.constant(2)
    T0 = s.Poly(T, p)

    def coef(p0):
        return [toct(uu) for uu in p0.all_coeffs()]

    def ev(P, x):
        y = zero
        for v in P:
            y = trim(y * x + v)
        return y

    s0, s1 = coef(T0), coef(T0.diff())
    for _ in range(5):
        w = trim(w - ev(s0, w) * inv(ev(s1, w)))
    assert not ev(s0, w)
    U0 = -w
    R0 = trim(-toct(n) * inv(w))
    V0 = trim((toct(k) - trim(R0 * R0)) * inv(U0))

    def sub(P):
        d = s.Poly(P, u, r, v)
        out = zero
        for (i, a0, k), vv in d.terms():
            h = toct(vv)
            for x1, N in [(U0, i), (R0, a0), (V0, k)]:
                for _ in range(N):
                    h = trim(h * x1)
            out += h
        return trim(out)

    rows = [
        [sub(row.diff(C)), sub(row.diff(M)), sub(row.subs({C: 0, M: 0}))]
        for row in gg[:5]
    ]
    mu = trim(sub(gg[5]) * inv(R0))
    rows[2] = [trim(x - y * mu) for x, y in zip(rows[2], rows[3])]
    f = rows[0]
    reduced = []
    for row in rows[1:]:
        reduced.append([trim(row[i] - trim(row[1] * f[i]) * inv(f[1])) for i in (0, 2)])
    (K, G0), (J, U0), (_Q, _N0), (C1, P0) = reduced
    return [
        K,
        J,
        C1,
        G0,
        U0,
        P0,
        trim(K * U0 - J * G0),
        trim(K * P0 - C1 * G0),
        trim(J * P0 - C1 * U0),
    ]


# Every monomial along each lower face, including all asserted cancellations.
def select(result, degree):
    return simp(
        ct.from_dict(
            {
                mm: vv
                for mm, vv in result.terms()
                if mm[1] <= len(degree) - 1 and mm[0] <= degree[mm[1]]
            }
        )
    )


def small():
    K1, _, _, _, _, _, R1, R2, _ = calc()
    assert s.expand(select(K1, [6, 0]) + B**2 * t**6 / 2 + z0) == 0
    # Upper cutoffs on t for powers 0,1,2,3 of z0.
    a0 = select(R1, [8, 4, 1, 0])
    b0 = select(R2, [8, 4, 1, 0])
    assert (
        s.expand(a0 + 6 * z0**3 - 2 * b * t * z0**2 - B * b * t**4 * z0 + B * Y * t**8)
        == 0
    )
    assert (
        s.expand(
            b0
            + s.Rational(45, 2) * z0**3
            - 9 * b * t * z0**2
            - 4 * B * b * t**4 * z0
            + 4 * B * Y * t**8
        )
        == 0
    )
    for rep in [a0, b0]:
        print("Small-angle faces", rep)


small()
