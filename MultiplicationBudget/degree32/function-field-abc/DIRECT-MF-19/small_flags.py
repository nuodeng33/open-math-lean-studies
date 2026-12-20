"""SMALL-FLAGS.md. Verify all small-K faces at bounded quartic flags."""

import sympy as sp
from flint import fmpq as Q

import small_constant as sc
from constant_fibre import (
    H4,
    A,
    D,
    G,
    J,
    Jw,
    K,
    L,
    Lam,
    P,
    T,
    Z,
    a,
    b,
    beta,
    g,
    k,
    names,
    one,
    p,
    ring,
    s3,
    substitute,
    u,
    w,
    x,
    y,
)
from division import B, S

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

rr = B[15]
r2 = B[14]
r3 = B[13]
dev = S[0]
Js = J - 2 * u**2 * D
G2 = G + 4 * L * u * D
J2 = Js - 2 * L * u * P - 4 * L * u * (x - 3 * a) * D - 4 * L * u * beta * A
sym = sp.symbols(" ".join(names))
av, bv, Lv, uv, wv, gv = sym[:6]
zv, yv, xv = sym[11:14]
qv = sym[26]
r14, r13 = sym[27:29]


def sy(f):
    return sp.sympify(str(f).replace("^", "**"), locals=dict(zip(names, sym)))


def head(poly, wt, deg, count_k=False):
    def weight(m):
        return sum(
            h * i for h, i in zip(wt, (*m[2:6], sum(m[26:]) - m[10] * int(count_k)))
        )

    out = {}
    for mon, c in poly.to_dict().items():
        assert weight(mon) <= deg
        if weight(mon) == deg:
            out[mon] = c
    return ring.from_dict(out)


def check(a0, b0):
    assert sp.cancel(a0 - b0) == 0


def common():
    wt = (1, 1, 1, 2, 1)
    for row, deg in zip([s3, A, D, P, G, J, Jw, Z], (2, 3, 3, 3, 5, 5, 5, 5)):
        head(row, wt, deg)
    assert A.derivative(5) == 2 * u and D.derivative(5) == 2 * w
    assert A.derivative(3) == 2 * g + 2 * (a - x) * u + K / 2
    assert A.derivative(4) == 2 * w
    assert D.derivative(3) == 2 * (3 * b - y) * u - 2 * (x - 3 * a) * w + 2 * Lam
    assert D.derivative(4) == 2 * g - 2 * (x - 3 * a) * u + K / 2
    for row, before in [(A, p), (D, beta)]:
        for mon in row.subs({3: 0, 4: 0}).to_dict():
            assert sum(mon[26:]) <= 1
            if sum(mon[26:]):
                assert mon[2] <= 1
        assert head(row.subs({3: 0, 4: 0}), wt, 3) == before * L**3
    assert head(s3, wt, 2) == 2 * u * w - T * L**2 + L * rr
    assert P.derivative(5) == 2 * k
    assert (
        head(P, wt, 3)
        == 2 * g * (rr / 2 - T * L - beta * u - p * w)
        + 3 * L**2 * (beta * u + p * w)
        + 8 * L * u * w
        + rr * L**2
    )
    for row in [J, Jw]:
        assert row.degrees()[5] == 2
        assert not any(row.degrees()[6:10])
    J0 = head(J, wt, 5)
    assert J.derivative(5).derivative(5) == 2 * (
        p * Lam - a * (beta * u - p * w) - T * u
    )
    assert J0.derivative(5).derivative(5) == 2 * (
        p * (rr / 2 - T * L) - a * (beta * u - p * w) - T * u
    )
    assert J0.derivative(5).subs({3: 0, 4: 0, 5: 0, 26: 0}) == 3 * p * T * L**3
    for row, U in [(J, u), (Jw, w)]:
        assert substitute(
            head(row, wt, 5), a=x * H4, b=y * H4, g=0 * one
        ) == -2 * U * L**2 * (L * rr + 2 * u * w)
    for row, deg in zip(
        [
            s3,
            A,
            D,
            P,
            2 * (g + K * H4) * G - g * (g - 3 * L**2 - K * H4) * (beta * A - p * D),
            J,
            Z,
        ],
        [2, 3, 3, 3, 7, 5, 5],
    ):
        assert all(
            deg - sum(m[2:5]) - 2 * m[5] - sum(m[26:]) >= 2
            for m in row.to_dict()
            if m[10]
        )
    print("Uniform bounds, pivots and large-g exclusions OK")


def modest():
    assert head(J, (0, 0, 1, 1, 2), 6) == -(rr**3) / 8
    wt = (4, 6, 7, 8, 9)
    rows = [s3, A, D, P, G]
    assert [head(f, wt, n) for f, n in zip(rows, (13, 14, 15, 17, 25))] == [
        L * rr + 2 * u * w,
        2 * u * g + w**2,
        u * rr + 2 * w * g,
        rr * (L**2 + g) + 8 * L * u * w,
        -5 * L * u**2 * rr + 4 * L * w**3 - 4 * u**3 * w + w * rr**2 / 4,
    ]
    for lv in (-1, 1):
        expr = sy(head(G, wt, 25)).subs({Lv: lv, qv: -2 * uv * wv / lv}) / (uv * wv)
        check(
            sp.cancel(expr).subs(wv**2, -6 * uv).expand().subs(uv**2, 3 * lv), -24 * lv
        )
    assert head(G, (2, 2, 3, 3, 3), 11) == 4 * L * w**3
    for wt in [(2, 3, 2, 3, 3), (0, 1, 0, 1, 1)]:
        pol = head(G, wt, 11 if wt[0] else 3)
        if wt[0]:
            assert pol == -(u**2) * (4 * (3 * b - y) * L * u + 5 * L * rr + 4 * u * w)
        else:
            # At the bounded L endpoint, keep terms carrying L or w.
            assert pol - pol.subs({2: 0, 4: 0}) == -(u**2) * (
                4 * (3 * b - y) * L * u + 5 * L * rr + 4 * u * w
            )
    print("Small-u,w and comparable single-axis heads OK")


def ordinary_axes():
    for sg in (1, -1):
        big = u if sg == 1 else w
        alpha = -y / 4 if sg == 1 else one
        change = {"b": (y - dev) / 4} if sg == 1 else {"a": (x - dev) / 4}
        for extra, f in enumerate([G, J if sg == 1 else Jw]):
            assert not f.derivative(25)
            faces = {}
            for m, cc in substitute(f, **change).to_dict().items():
                i = sum(m[2:5]) + 2 * m[5] + sum(m[26:]) - 5
                j = m[4 if sg == 1 else 3] + m[25] + sum(m[26:]) - 1
                h = sg * (m[3] - m[4]) - m[5] - m[25] - extra
                assert i <= 0 and 3 * i + h <= 0 and 2 * i + j + h <= 0
                if 3 * i + h == 0:
                    faces[m] = cc
            if extra:
                first = big * (
                    3 * L**3 * big * dev
                    - 2 * L**3 * rr
                    - 4 * L**2 * u * w
                    + 2 * alpha * big**3
                )
            else:
                first = -4 * sg * alpha * L * big**3
            assert ring.from_dict(faces) == first
    print("Both ordinary large axes OK")


def degenerate():
    # G2/u^3 is measured in units max(1,R|L|/|u|).
    for wt, n in [((0, 1, 0, 1, 1), 3), ((1, 2, 0, 2, 1), 6), ((1, 2, 1, 2, 2), 7)]:
        head(G2, wt, n)
    for wt, n in [((0, 1, 0, 1, 1), 3), ((1, 2, 0, 2, 1), 7)]:
        head(J2, wt, n)
    data = {bv: yv / 3, gv: (xv - av) * uv / 2}
    init = sy(head(J2, (1, 2, 1, 2, 2), 7)).subs({wv: 0, **dict.fromkeys(sym[26:], 0)})
    check(
        init.subs(data).subs(av, xv - zv / yv - Lv**2 / uv), 5 * yv * Lv**3 * uv**2 / 3
    )
    p0 = sy(head(P, (1, 2, 1, 2, 2), 4)).subs({wv: 0, **dict.fromkeys(sym[26:], 0)})
    check(p0.subs(data), -yv * uv**2 * (av - xv + zv / yv + Lv**2 / uv))
    # Next heads, after L^2/u has tended to zero.
    wt = (1, 3, 0, 3, 2)

    def reduced(f):
        val = sy(head(f, wt, 9)).subs(data).subs(av, xv - zv / yv) / uv**3
        return sp.expand(val.subs(wv, -qv * Lv / (2 * uv)))

    I = sp.factor(reduced(G2).subs(Lv, 0))
    C = sp.factor(reduced(J2).subs(Lv, 0))
    check(reduced(G2), I + qv * Lv / uv)
    check(
        reduced(J2),
        C + 5 * yv * Lv**3 / (3 * uv) + (xv * qv - zv * qv / (2 * yv) - r13) * Lv / uv,
    )
    s12, s10, s9, s7 = sym[14:18]
    v = zv / yv
    check(I, yv * (16 * xv**2 - 24 * xv * v + 6 * v**2 - 16 * s12 + 24 * s9 / yv) / 24)
    check(
        C,
        2 * s10 * yv / 3
        + 4 * s12 * yv * (v - xv) / 3
        - s7
        + s9 * (xv - v)
        + 2 * xv**3 * yv / 3
        - 4 * xv**2 * zv / 3
        + 3 * xv * yv * v**2 / 4
        - 5 * yv**3 / 27
        - yv * v**3 / 12,
    )
    check(sy(head(Z, wt, 10)).subs(data), yv * Lv * uv**3)
    print("Degenerate large-u axis and its two possible signs OK")


def linear(f, var, pivot):
    check(f.diff(var), pivot)
    return sp.cancel(-f.subs(var, 0) / pivot)


def bounded():
    # All orders are relative to u. Replace B_i/u by (y-3b) R_i/tau.
    wt = (0, 1, 0, 1, 1)
    r = yv - 3 * bv
    den = yv - 5 * bv
    dct = {gv: (xv - av) / 2, qv: r, **{i: r * i for i in sym[27:]}}

    def val(po, n):
        return sy(head(po, wt, n).subs({3: 1})).subs(dct)

    assert head(A, wt, 2) == 2 * u * g + (a - x) * u**2
    assert head(D, wt, 2) == (3 * b - y) * u**2 + rr * u
    check(
        val(P, 2),
        -(15 * av * bv - 3 * av * yv - 9 * bv * xv + 2 * zv + xv * yv - 2 * r * r13)
        / 2,
    )
    a0 = linear(val(P, 2), av, 3 * den / 2)
    w0 = linear(val(s3, 1), wv, 2)
    l0 = linear(val(G, 3).subs(wv, w0), Lv, r)

    def reduce(po):
        return sp.cancel(po.subs(wv, w0).subs(Lv, l0).subs(av, a0))

    J0 = reduce(val(Js, 3))
    Z0 = reduce(val(Z, 3))
    tpoly = sp.Poly(sp.cancel(216 * den**3 * J0), bv)
    assert tpoly.degree() == 6 and tpoly.LC() == -16875
    check(tpoly.eval(yv / 5), 8 * yv * (2 * r13 * yv + 2 * xv * yv - 5 * zv) ** 3 / 125)
    check(sp.diff(tpoly.as_expr(), sym[17]), -216 * den**3)
    assert not tpoly.as_expr().has(sym[30])
    check(Z0.diff(sym[30]), r)
    check(reduce(w0).diff(sym[30]), -r / 2)
    print("Bounded L: sextic and two R11 slopes OK")


E, Ra, Rb, F, Gf, H, Y0 = sc.E, sc.R, sc.S1, sc.F, sc.Gf, sc.H, sc.Y0
flags = [
    sc.split(pol, 2)
    for pol in (4 * T * u * w + 2 * k * Lam, 4 * T * u * w + 2 * k * (k + 2 * Lam))
]
# sc.split uses x,y,a,b,z,eta for p,beta,x,y,r,h.
pp, bb, hh = sym[13], sym[12], sym[9]
mv = sym[11]
idx = [3, 4, 5, 9, 11]


def centre(row):
    return sp.factor(sy(row).subs({wv: uv, gv: -1 / (2 * uv), mv: hh + 2 * uv**2}))


def balanced():
    d = pp * bb
    check(centre(F[0]), d * (2 * uv + 1) * (hh + 8 * uv**2 + 4 * uv) / (2 * uv))
    check(
        centre(H[0]),
        -pp
        * d
        * (2 * uv + 1) ** 2
        * (4 * hh * uv + hh + 8 * uv**3 + 4 * uv**2)
        / (8 * uv**2),
    )
    check(
        centre(Y0[0]),
        d * (2 * uv + 1) * (2 * hh * uv - hh + 40 * uv**3 + 20 * uv**2) / (8 * uv**2),
    )

    j = sp.Symbol("j")
    tv = 3 * d / 4 + j
    dom = [
        2 * uv * wv + hh - tv,
        2 * gv * uv + pp,
        2 * gv * wv + bb,
        (3 - 2 * gv) * (bb * uv + pp * wv) + 8 * uv * wv - 2 * gv * tv + (gv + 1) * hh,
    ]
    hm = (d - mv) / 4
    check(
        sp.Matrix(dom)
        .jacobian([uv, wv, gv, hh])
        .det()
        .subs({uv: -pp / 2, wv: -bb / 2, gv: 1, hh: d / 4 + j}),
        d + 4 * j,
    )
    gg = sy(sc.gg)
    jr = sy(sc.jrow) - (av + pp) * (d - mv) * gg / 32
    hat = -((3 * d - mv) / 4) + hm / 2 - (bv - bb) * pp / 8 - (av - pp) * bb / 8
    jw = sp.cancel((bb * jr - hm * hat * gg) / pp)
    assert not sp.denom(jw).has(pp)
    # Derivatives here are with respect to S3, the c3 pivot.
    check(jw.diff(sym[22]).subs(pp, 0), bb * mv**2 / 32)
    print("Both balanced centres and p=0 continuation OK")


def three_halves():
    vals = {3: Q(-1, 3), 4: Q(-1, 3), 5: Q(3, 2), 9: Q(4, 9), 11: Q(2, 3)}

    def at(pol):
        return sy(pol.subs(vals))

    rows = [E, Ra, Rb, F, H]
    matrix = sp.Matrix([[at(r[0].derivative(i)) for i in idx] for r in rows])
    check(matrix.det(), pp**5 * bb**4 / 6)
    vec = -matrix.inv() * sp.Matrix([at(r[1]) for r in rows])

    def first(r):
        return sp.cancel(
            at(r[1]) + sum(q0 * at(r[0].derivative(i)) for i, q0 in zip(idx, vec))
        )

    check(at(Y0[0]), 0)
    check(at(flags[0][0]), 8 * pp**2 * bb**2 / 81)
    check(at(flags[1][0]), 0)
    check(at(sc.split(k, 1)[0]), 2 * pp * bb / 9)
    check(sp.diff(first(Y0), sym[30]), pp * bb / 9)
    check(sp.diff(first(flags[1]), sym[30]), -1152 * (pp * bb) ** 2 / 5832)
    pol = sp.Poly(sp.cancel((1152 * pp**3) * at(Gf[1]).subs(bb, 3 * mv / pp)), pp)
    assert pol.degree() == 6 and pol.LC() == 25 * bv
    check(pol.eval(0), 2700 * mv**3)
    check(sp.diff(pol.as_expr(), sym[15]), 2592 * mv * pp**2)
    assert not pol.as_expr().has(sym[30])
    print("Gamma=3/2 sextic, chart signs and slopes OK")


def resonance():
    def at(pol):
        return sy(sc.star(pol).subs({9: 0}))

    V = (bb * at(Ra[1]) - pp * at(Rb[1])) / (2 * pp * bb)
    vec = (0, V, at(Ra[1]) / pp, 0, at(E[1]) / (pp * bb) - V)
    dc = (1, 1, 2, 0, -2)

    def first(row):
        return sp.cancel(
            at(row[1]) + sum(v0 * at(row[0].derivative(i)) for i, v0 in zip(idx, vec))
        )

    def mixed(row):
        return sp.cancel(
            sum(dj * at(row[1].derivative(i)) for dj, i in zip(dc, idx))
            + sum(
                dj * vv * at(row[0].derivative(i).derivative(ic))
                for dj, i in zip(dc, idx)
                for vv, ic in zip(vec, idx)
            )
        )

    for row in (H, Y0, flags[1], Gf):
        check(first(row), 0)
    check(first(F).subs(bb, mv / pp), sy(sc.A9))
    check(mixed(H), -2 * pp * first(F) - (av + pp) * mixed(Gf) / 8)
    pol = sp.Poly(sp.cancel((16 * pp**3) * mixed(Gf).subs(bb, mv / pp)), pp)
    assert pol.degree() == 6 and pol.LC() == bv
    check(pol.eval(0), 4 * mv**3)
    check(sp.diff(pol.as_expr(), sym[15]), 32 * mv * pp**2)
    eps = sp.Symbol("eps")
    for row, n, c in [(flags[0], 1, 4), (flags[1], 2, 14)]:
        chk = centre(row[0]).subs({hh: 6 * eps, uv: -sp.Rational(1, 2) + eps})
        check(sp.limit(chk / eps**n, eps, 0), c * pp**2 * bb**2)
    X, Z1, C, d, tau = sp.symbols("X W C d tau")
    lam = d * Z1 / tau
    t0 = d * (8 * X**2 - 2 * X * Z1) + lam * C
    t1 = pp * d * (2 * Z1 * X**2 - 4 * X**3) - 2 * pp * lam * C * X
    check(
        sp.Matrix([t0, t1])
        .jacobian([X, Z1])
        .det()
        .subs({Z1: 6 * X, C: 2 * X * tau / 3}),
        8 * X**3 * d**2 * pp,
    )
    print("Small-K resonance, guards and orientation OK")


if __name__ == "__main__":
    common()
    modest()
    ordinary_axes()
    degenerate()
    bounded()
    balanced()
    three_halves()
    resonance()
