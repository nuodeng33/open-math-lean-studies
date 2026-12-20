"""Real noncollapsed B angles at theta infinity.
Run from DIRECT-MF-19 with python -B b_angles.py.
SymPy for exact expressions, python-flint for exact eliminants
and certified Arb intervals. Run with asserts enabled.
"""

from math import factorial

import flint as fl
import sympy as sp
from b_seven import rows
from flint import fmpz_mpoly_ctx as ctx
from flint import fmpz_poly as poly

fl.ctx.prec = 380
u, v, d, w, s, e, t, T = xx = sp.symbols("u v d w s e t T")
p, q, k, l, h, X, Y = sp.symbols("p q k l h X Y")
A, B = p + 2 * k, q + 2 * l
chi = h + A * l + B * k - 2 * k * l
a, b, g = A + k, B + l, chi + A * l + B * k
weights = (4, 6, 7, 8, 10, 11, 12, 9)
vals = (1, 1, 1, 2, 2, 2, 3, 1)


def coeff(m):
    n = sum(m)
    j = sum(m[:4])
    r = 33 - sum(k * t for k, t in zip(m, weights))
    if r < 0:
        return 0
    y = [1, 0, A + 2 * a, B + 2 * b, 0, 2 * g + 2 * a * b + chi + 2 * a * B + 2 * b * A]
    f = [1, 0, -n * a, -n * b, 0, -n * g + n * (n + 1) * a * b]
    g1 = [1, 0, j * k, j * l, 0, j * (j - 1) * k * l]
    assert r <= 5
    co = sum(
        y[ii] * f[jj] * g1[r - ii - jj]
        for ii in range(r + 1)
        for jj in range(r - ii + 1)
    )
    return (
        sp.Rational(
            (-1) ** (n + 1) * factorial(n - 1), sp.prod(factorial(j) for j in m)
        )
        * co
    )


top = 0
for m0 in rows(weights):
    m1 = sum(k * t for k, t in zip(m0, vals))
    if m1 >= 7:
        term = sp.expand(coeff(m0) * sp.prod(a**b for a, b in zip(xx, m0)))
        if m1 > 7:
            assert term == 0
        else:
            top += term
new = sp.expand(top.subs({v: X + (A - k) * u, d: Y + (B - l) * u}))

assert sp.expand(new.diff(w, t) - 3 * (-2 * T * u - 2 * X * Y + h * u**2)) == 0


def zero_u():
    m = sp.Matrix([[new.diff(i, j).subs(u, 0) for j in [Y, e]] for i in [X, s]])
    gg = sp.Matrix([new.diff(i).subs({u: 0, X: 0, s: 0}) / p for i in [Y, e]])
    assert m == sp.Matrix(
        [[-6 * t * w, -3 * w**2], [-3 * w**2, 2 * t]]
    ) and gg == sp.Matrix([w**3, 0])
    K = (-m.inv() * gg).applyfunc(sp.factor)
    assert (
        sp.cancel(K[0] - 2 * t * w**2 / (3 * (4 * t**2 + 3 * w**3)))
        == sp.cancel(K[1] - w**4 / (4 * t**2 + 3 * w**3))
        == 0
    )
    ff = {X: p * K[0], s: p * K[1], Y: q * K[0], e: q * K[1]}
    r = t * t / w**3
    s0 = p * q * t / (T * w)
    wrow = new.diff(w).subs(u, 0).subs(ff)
    trow = new.diff(t).subs(u, 0).subs(ff)
    assert (
        sp.cancel(
            wrow * 3 * (4 * r + 3) ** 2 / (T * w**2)
            - (40 * r + 12) * s0
            + 9 * (4 * r + 3) ** 2
        )
        == 0
    )
    assert (
        sp.cancel(
            trow * (-3 * t) * (4 * r + 3) ** 2 / (2 * T * w**3)
            - (4 * r - 3) * s0
            + 3 * r * (4 * r + 3) ** 2
        )
        == 0
    )
    assert new.diff(t).subs({u: 0, w: 0, s: 0, e: 0}) == 2 * T * t


zero_u()

z, b0 = sp.symbols("z b0")
C = sp.symbols("C")
f = sp.expand(new.subs({u: 1, w: z, t: b0}))
M = sp.Matrix([[f.diff(i, j) for j in (Y, e)] for i in (X, s)])
basis = [X, s, Y, e]
zeros = {i: 0 for i in basis}
g = sp.Matrix([f.diff(i).subs(zeros) / p for i in [e, Y]][::-1])
D = sp.factor(M.det())
r0, r1 = [sp.factor(v) for v in -M.adjugate() * g]
L = sp.factor(f.diff(T))
H = sp.factor(f.diff(h))
R = sp.factor(sp.cancel(f.subs(zeros).diff(p, q) * D + (g[0] * r0 + g[1] * r1)))

R0 = f.subs(zeros).diff(p, q)
U = sp.Matrix([X, s])
V0 = sp.Matrix([Y, e])
assert (
    sp.expand(
        f - T * L - h * H - p * q * R0 - (U.T * M * V0)[0] - (q * U + p * V0).dot(g)
    )
    == 0
)
assert sp.expand(R0) == 2 * b0 - 2 * z + sp.Rational(6, 7)
assert sp.discriminant(sp.discriminant(D, b0), z) != 0
assert sp.degree(sp.gcd(D.coeff(b0, 2), D.coeff(b0)), z) == 0
assert sp.discriminant(sp.discriminant(L, b0), z) != 0

c = sp.symbols("c")
a3 = 3 * z**3 - 6 * z**2 + 9 * z - 4
a6 = 12 * z**6 - 48 * z**5 + 95 * z**4 - 104 * z**3 + 78 * z**2 - 36 * z + 7
b3 = -(z**2) / 2 + 2 * z - sp.Rational(5, 6)


def red(v):
    m, n = sp.cancel(v.subs(b0, b3)).as_numer_denom()
    return sp.rem(m * sp.invert(n, a3, z), a3, z)


a = D / M[1, 1]
g1 = -r0 / M[1, 1]
r = f.subs(zeros).diff(p, q) - sp.cancel(g[1]) ** 2 / M[1, 1]
V = red(H) + c * red(r)
M1 = sp.Matrix([[red(v.diff(i)) for v in (a, g1)] for i in (z, b0)])
A = sp.Matrix(
    [
        [
            red(7 * H * L.diff(i) / (6 * L) - H.diff(i)),
            red(7 * r * L.diff(i) / (6 * L) - r.diff(i)),
        ]
        for i in (z, b0)
    ]
)
J = red(M1.det())
F = (M1.adjugate() * A / J).applyfunc(red)
N, S = F * sp.Matrix([1, c])
disc = sp.expand(S**2 - 4 * c * N)
Q0 = sp.expand(
    3 * (2 * N - 1) * (6 * red(L)) ** 2 - 6 * 6 * red(L) * 7 * V - 2 * (7 * V) ** 2
)


def singular():
    assert (
        sp.gcd(sp.resultant(r0, D, b0), sp.resultant(r1, D, b0)).as_poly(z).monic()
        == (a3 * a6).as_poly(z).monic()
    )
    assert sp.Poly(a6, z).count_roots(-sp.oo, sp.oo) == 0
    assert sp.Poly(a3, z).count_roots(-sp.oo, sp.oo) == 1
    bpoly = sp.Poly(sp.subresultants(r0, D, b0)[-2], b0)
    assert red(bpoly.as_expr()) == 0 and sp.gcd(bpoly.nth(1), a3) == 1
    assert all(red(i) == 0 for i in (r0, r1, M[0, 0], M[0, 1], D, sp.cancel(g[0])))
    assert all(red(i) != 0 for i in (M[1, 1], L, J))
    assert red(g[1] / M[1, 1]) + 3 * z / 8 == 0
    assert red(J + 3 * (z - 1) * (z - 2) / 2) == 0


singular()
sV, sN, sS, sDisc, sQ, sL = V, N, S, disc, Q0, red(L)


def eqs(c):
    Z = sp.expand(7 * (D * H + c * R))

    def ang(i):
        return sp.expand(
            7 * D * Z * L.diff(i) - 6 * L * (D * Z.diff(i) - Z * D.diff(i))
        )

    return Z, *[ang(i) for i in (z, b0)]


ctx0 = ctx.get(("z", "b0", "C"))
zz, bb, cc = ctx0.gens()


def fp(v):
    P = sp.Poly(v, z, b0, C, domain="ZZ")
    return ctx0.from_dict({m: int(c) for m, c in P.terms()})


def op(v, i=0):
    d = [0] * (v.degrees()[i] + 1)
    for m, c in v.terms():
        d[m[i]] = c
    return poly(d)


Z, F, G = map(fp, eqs(C))
dl, dd, rr = map(fp, [L, D, r0])

B = G.derivative("C")
A = G - B * cc
Y1 = Z.derivative("C")
Y0 = Z - Y1 * cc
W = (F * B - G * F.derivative("C")) // (588 * dd**2 * dl)
NN = -6 * dl * B
WW = Y0 * B - Y1 * A
Q1 = -(6 * A * rr**2 + 3 * B * dd**2) * (36 * dl**2 * B) + 6 * NN * dd * WW - 2 * WW**2


def Q(F):
    B = F.derivative("C")
    A = F - cc * B
    V = (Y0 * B - Y1 * A) // (dd * dl)
    assert Y0 * B - Y1 * A == V * dd * dl and (A % dd**2).is_zero()
    return -(6 * A * rr**2 + 3 * B * dd**2) * (36 * B) // dd**2 - 36 * B * V - 2 * V**2


Qf, Qg = Q(F), Q(G)
assert Qg == Q1 // (dd**2 * dl**2)


def re(P):
    out = []
    for m, k in P.complex_roots():
        if m.imag.is_zero():
            out.append(m.real)
        else:
            assert not m.imag.contains(0)
    return out


def ev(P, Z, T, C=0):
    return sum(
        a * (Z ** int(i)) * (T ** int(j)) * (C ** int(k)) for (i, j, k), a in P.terms()
    )


def rang(X):
    assert X.rel_accuracy_bits() > 50
    return round(float(X), 10)


def su(P):
    return P.primitive()[1]


def guard():
    assert su(dd.resultant(dl, 1)).gcd(W.resultant(dd, 1)).is_constant()
    assert su(dd.resultant(dl, 1)).gcd(W.resultant(dl, 1)).is_constant()
    assert dd.resultant(dl, 1).degrees()[0] == 8
    assert dl.resultant(Z, 1).degrees()[0] == 15

    # W is the determinant of the 3 equations linear in (1,C,V)
    def col(p):
        return [
            7 * p * dd,
            p.derivative(0) * dd - p * dd.derivative(0),
            p.derivative(1) * dd - p * dd.derivative(1),
        ]

    ind1 = col(Y0)
    ind2 = col(Y1)
    ind3 = [6 * dl, dl.derivative(0), dl.derivative(1)]
    det = sum(
        ind1[i]
        * (
            ind2[(i + 1) % 3] * ind3[(i + 2) % 3]
            - ind2[(i + 2) % 3] * ind3[(i + 1) % 3]
        )
        for i in range(3)
    )
    assert det == 98 * W * dd**2


guard()


def sinc(expr):
    out = sp.Poly(expr, z, c).clear_denoms()[1]
    return fp(out.as_expr().subs(c, C))


def si(X):
    assert not X.contains(0)
    return int(X > 0) * 2 - 1


def sroots():
    (zr,) = re(op(fp(a3)))
    assert ev(sinc(sL), zr, 0) > 0

    def pair(P):
        n = sp.Poly(P, c)
        a, b, d = [ev(sinc(P), zr, 0, i) for i in (0, 1, -1)]
        m = (b - d) / 2
        k = (b + d) / 2 - a
        assert n.degree() == 2 and m * m - 4 * k * a > 0
        R = (m * m - 4 * k * a).sqrt()
        return sorted([(-m - R) / (2 * k), (-m + R) / (2 * k)])

    ds = pair(sDisc)
    qs = pair(sQ)
    assert qs[0] < ds[0] < qs[1] < ds[1]

    def count(p, q):
        cc = fl.arb(p) / q
        assert si(ev(sinc(sV), zr, 0, cc)) != 0
        n = 2 * int(si(ev(sinc(sDisc), zr, 0, cc)) > 0)
        return n, n * int(si(ev(sinc(sQ), zr, 0, cc)) > 0)

    return qs[0], count


def wall():
    opts = []
    for i in (0, 1):
        r0 = op(W.resultant(Qg, 1 - i), i)
        r1 = op(W.resultant(Qf, 1 - i), i)
        fac = r0.gcd(r1).factor()[1]
        assert sorted((m.degree(), k) for m, k in fac) == [(3, 8), (6, 8), (89, 1)]
        r1 = next(m for m, k in fac if m.degree() == 89)
        r2 = next(m for m, k in fac if m.degree() == 3)
        r3 = next(m for m, k in fac if m.degree() == 6)
        assert len(re(r1)) == 11 and len(re(r2)) == 1 and not re(r3)
        assert (
            r2 == op(fp(a3))
            if i == 0
            else (op(fp(sp.resultant(a3, 6 * (b0 - b3), z)), 1) % r2).is_zero()
        )
        opts.append(re(r1) + re(r2))
    out = []
    for iz, z0 in enumerate(opts[0]):
        for it, t0 in enumerate(opts[1]):
            if any(not ev(v, z0, t0).contains(0) for v in (W, Qf, Qg)):
                continue
            if iz == 11 and it == 11:
                continue
            assert not ev(dd, z0, t0).contains(0)
            a0 = ev(A, z0, t0)
            b1 = ev(B, z0, t0)
            assert not b1.contains(0)
            c0 = -a0 / b1
            out.append(c0)
    assert len(out) == 11
    return out


def lead(P, i):
    n = P.degrees()[i]
    return ctx0.from_dict({m: c for m, c in P.terms() if m[i] == n})


def projected():
    out = []
    for i in (0, 1):
        fac = F.resultant(G, 1 - i).factor()[1]
        assert sorted((int(m.degrees()[i]), int(k)) for m, k in fac) == [
            (0, (4, 8)[i]),
            (3, 4),
            (6, 4),
            (8, 1),
            (15, 1),
            (46, 1),
        ]
        fac = {int(m.degrees()[i]): m for m, k in fac}
        assert fac[0] == cc
        for n, a in [(8, dd), (15, Z)]:
            assert su(a.resultant(dl, 1 - i)) in (fac[n], -fac[n])
        expected = cc ** (2 + i) * (zz, bb)[i] ** 15
        assert su(lead(fac[15], i)) in (expected, -expected)
        expected = (
            (2 * cc - 1) ** (1 + i)
            * (640 * cc**2 - 2880 * cc + 3969) ** (2 + i)
            * (cc - 2) ** (2 * i)
            * (zz, bb)[i] ** 46
        )
        assert su(lead(fac[46], i)) in (expected, -expected)
        if i == 0:
            assert fac[3] == fp(a3) and fac[6] == fp(a6)
            z46 = spec(fac[46], 0, 8, 5)
            for v in [dd, dl, Z]:
                assert z46.gcd(spec(v.resultant(G, 1), 0, 8, 5)).degree() == 0
        out.append(fac)
    return out


def spec(v, i, p, q):
    d = int(v.degrees()[i])
    n = int(v.degrees()[2])
    coef = [0] * (d + 1)
    for m, c in v.terms():
        coef[int(m[i])] += c * p ** int(m[2]) * q ** (n - int(m[2]))
    return poly(coef)


Fz, Fb, Gz, Gb = [v.derivative(i) for v in (F, G) for i in (0, 1)]


def reg(Ps, p, q):
    opts = []
    for i, fac in enumerate(Ps):
        a = {n: spec(v, i, p, q) for n, v in fac.items()}
        prod = poly([1])
        for n, v in a.items():
            assert v.degree() == n
            prod *= v
        assert prod.gcd(prod.derivative()).degree() == 0
        if i == 0:
            opts.append(re(a[46]))
        else:
            opts.append(re(prod))
    assert spec(lead(F, 1), 0, p, q).gcd(spec(lead(G, 1), 0, p, q)).degree() == 0
    c = fl.arb(p) / q
    ans = []
    for z0 in opts[0]:
        match = []
        for b1 in opts[1]:
            if any(not ev(v, z0, b1, c).contains(0) for v in [F, G]):
                continue

            def fv(v, z0=z0, b1=b1):
                return ev(v, z0, b1, c)

            l0, d0, r0, z1 = map(fv, (dl, dd, rr, Z))
            assert all(not i.contains(0) for i in (l0, d0, z1))
            V = -z1 / (6 * d0 * l0)
            Q = 3 * (2 * c * (r0 / d0) ** 2 + 2 * V - 1) - 2 * V**2
            J = fv(Fz) * fv(Gb) - fv(Fb) * fv(Gz)
            kp = -si(l0) * si(J)
            match.append((kp, si(Q)))
        assert len(match) == 1
        ans += match
    return (
        len(ans),
        sum(k for k, Q in ans),
        sum(int(Q > 0) for k, Q in ans),
        sum(k for k, Q in ans if Q > 0),
    )


def full():
    sw, cnt = sroots()
    walls = sorted([sw, *wall(), fl.arb(0), fl.arb("0.5"), fl.arb(2)])
    samples = [
        "-30",
        "-15",
        "-5",
        "-1",
        "-0.1",
        "0.005",
        "0.1",
        "0.55",
        "1",
        "1.4",
        "1.472",
        "1.6",
        "2.1",
        "3.1",
        "11",
        "20",
    ]
    assert len(walls) + 1 == len(samples)
    Ps = projected()
    ks = []
    for i, name in enumerate(samples):
        beta = sp.Rational(name)
        p, q = int(beta.p), int(beta.q)
        x = fl.arb(p) / q
        if i > 0:
            assert walls[i - 1] < x
        if i < len(walls):
            assert x < walls[i]
        a, b, d, k = reg(Ps, p, q)
        ds, qs = cnt(p, q)
        print(name, a + ds, b + ds, d + qs, k + qs)
        assert b + ds == (2 if x < fl.arb("0.5") else 4)
        ks.append(k + qs)
    assert ks == [0, 2, 1, 0, 1, 1, 0, 1, 2, 3, 2, 1, 1, 2, 1, 0]
    print("walls", [rang(i) if not i.is_zero() else 0 for i in walls])


if __name__ == "__main__":
    full()
