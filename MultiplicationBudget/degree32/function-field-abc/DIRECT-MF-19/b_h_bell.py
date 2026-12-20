"""Exact critical systems at h=0, B=ell; the Y21 coefficient stays free."""

import sympy as sp
from b_growth import (
    A,
    B,
    chi,
    ctx,
    e,
    gs,
    head,
    k,
    names,
    s,
    sub,
    t,
    u,
    v,
    zero,
)
from b_growth import l as ell
from b_hzero import Ca as CC
from b_hzero import Ga as G
from b_hzero import Ja, cut, de, ds, ra
from b_hzero import Pa as PP
from b_hzero import Qa as QQ
from b_hzero import a as aa
from b_hzero import sig as s0
from b_hzero import top as deg

assert Ja.derivative(len(gs) - 1) == u
JJ = Ja - aa * u


def wt(arr, al=0):
    w0 = [0] * len(gs)
    w0[: len(arr)] = arr
    w0[-1] = al
    return w0


def coeff(obj, i, r):
    return ctx.from_dict(
        {m[:i] + (0,) + m[i + 1 :]: c for m, c in obj.to_dict().items() if m[i] == r}
    )


def rc(poly):
    return sub(poly, s=s + ds, e=e + de)


r3, r5, r6 = ra
r0 = cut(rc(r3) + G.derivative(0))
r2 = cut(rc(r6) + G.derivative(2))
sw1 = cut(2 * CC)
dx = cut(rc(r5) + G.derivative(1))


def hh(poly):
    return sub(poly, B=ell + B)


def tr0(poly):
    return hh(cut(poly))


dxp = hh((dx + A * sw1) // aa)
dup = hh((r0 + (u - 2 * A * k) * sw1) // aa)
dyp = hh(r2 // aa)
wa = wt([0, 1, 0, 1, 0, -1, 3, 0, 0, -1, 0, 0, -1], 0)

pu, px, py = [hh(rc(z)) for z in (r3, r5, r6)]
G0, P0, Q0, C0, J0 = [hh(z) for z in (G, PP, QQ, CC, JJ)]
psi = (
    J0
    + P0 * s
    + Q0 * e
    + C0 * s * s
    + G0 * t
    + 2 * s * e * t
    + (e**3 - 3 * k * s * s * e - ell * s**3) / 3
)
wtA = wt([1, 3, 0, 3, 4, 2, 6, 0, 0, -3, 0, 0, -1], 1)
wtB = wt([1, 2, 0, 2, 3, 2, 4, 0, 0, -1, 0, 0, 0], 1)
wtC = wt([2, 3, 1, 4, 5, 4, 6, 0, 0, 0, 0, 0, 0], 2)


names1 = {n: sp.symbols(n) for n in names}


def ss(poly):
    return sp.sympify(str(poly).replace("^", "**"), locals=names1)


def cap(obj, ws, hi=None):
    if not obj:
        return -100
    d00 = deg(obj, ws)[0]
    if hi is not None:
        assert d00 <= hi, (d00, hi)
    return d00


def mid(obj, n1, n2, n3):
    # h at B has weight zero and tends to zero, so retain powers of h with
    # the uniform weight 2a-1 even if h vanishes faster.
    wh = wtC[:]
    wh[12] = 1
    for ws, cc in zip([wtA, wtB, wh], [n1, n2, n3]):
        cap(obj, ws, cc)
    assert head(head(obj, wtA, n1), wtB, n2) == head(head(obj, wh, n3), wtB, n2)
    return head(head(obj, wtA, n1), wtB, n2)


# w=O(max(X,U^2))
for ws in [wtA, wtB, wtC]:
    X0, W0 = ws[1], ws[3]
    cap(psi.derivative(2) - t * G0.derivative(2), ws, 2 * X0 + 2 * W0)
    assert psi.degrees()[3] <= 3
    cap(G0.derivative(2), ws, X0 + W0)
    assert deg(coeff(G0.derivative(2), 3, 1), ws)[1] == -6 * v
    cap(psi.derivative(3) - t * G0.derivative(3), ws, X0 + 2 * W0)
assert (
    deg(coeff(psi.derivative(3) - t * G0.derivative(3), 3, 2), wtA)[1] == -3 * ell * v
)
print("w bounds")
# Interior leading forms
pol = mid(psi, 12, 9, 15)
expect = (
    55 * u**3 * v**3 * ell / 3
    + 5 * u**3 * v * t * ell
    + 15 * u**2 * v**2 * s * ell / 2
    + 11 * u * v**4 * chi / 2
    - 5 * u * v**3 * e
    + 3 * u * v**2 * t * chi
    + 11 * v**5 * B / 10
    + v**3 * s * chi
    + v**3 * t * B
    - s**3 * ell / 3
    + 2 * s * e * t
)
assert pol == expect
assert (
    mid(pu, 5, 4, 7)
    == -15 * u * u * v * ell
    - 15 * u * v * ell * aa
    - 3 * v**2 * chi
    - 5 * v * ell * aa**2
    + s * ell * aa
)
assert (
    mid(px, 3, 3, 6)
    == -5 * u**3 * ell
    - 15 * u**2 * ell * aa / 2
    - 6 * u * v * chi
    - 5 * u * ell * aa**2
    - 3 * v**2 * B
    - v * chi * aa
    - e * aa
    - ell * aa**3
)
print("interior forms")

for ws in [wtA, wtB, wtC]:
    ww0 = ws.copy()
    ww0[9] = 0
    M0, T0, RW = ws[0], ws[1], ws[3]
    cap(sub(px + 3 * B * v**2, w=zero), ww0, 3 * M0)
    cap(sub(py, w=zero), ww0, T0 + RW)
    cap(py, ws, T0 + RW)
    cap(psi.derivative(4) - 2 * e * t, ws, 2 * T0 + 2 * M0)
    cap(psi.derivative(5) - 2 * s * t, ws, 3 * T0 + M0)
    cap(dyp, ws, T0 + M0)
print("b estimate pass")
assert mid(dup, 4, 3, 5) == -15 * u * v * ell - 5 * v * ell * aa + s * ell
assert (
    (dx + A * sw1) % aa == zero
    and (r0 + (u - 2 * A * k) * sw1) % aa == zero
    and r2 % aa == zero
)


def critical():
    U, X, HH, BB, EE, SS, TT, AA = sp.symbols("u v chi B e s t T29")
    w, _d1, Cnew, dlt = sp.symbols("w d1 CF Delta")
    A1, K, L1, theta, T7, T9 = sp.symbols("A k l r T7 T9")
    m1 = sp.symbols("d")
    h0 = sp.symbols("H")
    r0 = sp.Rational
    # Normalize with X=1, actual ell=L1 in the symbolic data.
    base = A1 * K**2 * L1 - L1**3 + K**3 * L1
    vals = {theta: base + L1 * Cnew - h0 * AA * L1 / 2, HH: 0, BB: 0}
    m00 = ss(hh(s0)).subs(vals)
    T9v = sp.solve(m00 - L1 * h0 * AA, T9)[0]
    T7v = sp.solve(
        -15 * A1**2 * L1
        + 30 * A1 * K * L1
        + 4 * T7
        + 25 * K**2 * L1
        - 16 * L1 * sp.symbols("y28")
        - 12 * L1 * dlt,
        T7,
    )[0]
    D0 = sp.solve(ss(head(C0, wtA, 3)), m1)[0]
    ccvals = {
        m1: D0,
        theta: vals[theta],
        HH: h0 * L1,
        BB: BB * L1,
        EE: EE * L1,
        T7: T7v,
        T9: T9v,
    }

    def ns(expr):
        expr = expr.subs(ccvals, simultaneous=True).subs({T7: T7v})
        return sp.expand(expr / L1)

    w0 = w - X * (A1 - K) / 2
    f0 = ns(ss(head(psi, wtA, 12)))
    f1 = ns(ss(pol))
    add = (
        dlt * w0 * X**3
        - w0**3 * X
        + (-Cnew + 5 * h0 * AA / 8) * X**4
        - Cnew * X**2 * TT
    )
    assert sp.expand(f0 - f1 - add) == 0
    assert (
        sp.expand(ss(head(psi.derivative(2), wtA, 12)) + (6 * X * TT + 5 * X**3) * w0)
        == 0
    )
    E0 = ns(ss(head(pu, wtA, 5))).subs(X, 1)
    E1 = ns(ss(head(px, wtA, 3))).subs(X, 1)
    assert (
        sp.expand(
            E1
            + 5 * U**3
            + 15 * U**2 * AA / 2
            + 6 * U * h0
            + 5 * U * AA**2
            + 3 * BB
            + 3 * h0 * AA
            + EE * AA
            + AA**3
            - 2 * Cnew
        )
        == 0
    )

    def gradients(f0):
        return [p0.subs(X, 1) for p0 in [f0.diff(v0) for v0 in (U, X, SS, EE, TT)]]

    common = gradients(f1) + [E0, E1 - 2 * Cnew, h0 * AA]
    for k0 in (U, SS, h0, AA, EE):
        assert list(
            sp.groebner(
                [p0.subs(k0, 1) for p0 in common],
                *[z0 for z0 in (TT, EE, h0, AA, U, SS, BB) if z0 != k0],
                order="grevlex",
            )
        ) == [1]
    print("interior unit ideals OK")
    D2 = sp.symbols("D2")
    fcut = f1 + (
        -Cnew * X**2 * TT + (D2 - Cnew + 5 * h0 * AA / 8) * X**4 - h0 * AA * TT**2 / 2
    )
    rows = [m.subs(TT, -r0(5, 6)) for m in gradients(fcut)] + [E0, E1]
    gb = sp.groebner(rows, h0, SS, EE, U, BB, D2, Cnew, AA, domain=sp.QQ)
    assert gb.reduce(U**2)[1] == 0
    gb = sp.groebner(rows + [U], h0, SS, EE, U, BB, D2, Cnew, AA, domain=sp.QQ)
    for m in (
        SS,
        h0 + 5 * AA**2 / 3,
        EE + AA**2,
        BB - 20 * AA**3 / 9,
        Cnew - 5 * AA**3 / 6,
        D2 + Cnew / 6,
    ):
        assert gb.reduce(m)[1] == 0
    print("secondary principal form and obstruction OK")


critical()


def cusp():
    D, A1, K, _W1, L1, t1, _theta = sp.symbols("d A k w l T7 r")
    U = names1["u"]
    AA = names1["T29"]
    d0 = sp.solve(ss(head(tr0(CC), wa, 1)), D)[0]
    base = A1 * K**2 * L1 - L1**3 + K**3 * L1
    CF, Delta, H = sp.symbols("CF Delta H")
    vs = {"w": (A1 - K) / 2, "v": 1, "chi": 0, "B": 0, "r": base + CF * L1}
    T9v = sp.solve(ss(hh(s0)).subs(vs), names1["T9"])[0]
    T7v = sp.solve(
        -15 * A1**2 * L1
        + 30 * A1 * K * L1
        + 4 * t1
        + 25 * K**2 * L1
        - 16 * L1 * sp.symbols("y28")
        - 12 * L1 * Delta,
        t1,
    )[0]
    vals = vs | {"T9": T9v, "T7": T7v, "d": d0, "B": 2 * CF * L1 / 3, "chi": H * L1}

    def pv(poly):
        return sp.factor(ss(deg(poly, wa)[1]).subs(vals).subs(vals).subs(vals) / L1)

    for pol1, n in zip(
        (
            tr0(G.derivative(0)),
            tr0(JJ.derivative(1)),
            dup,
            dxp,
            dyp,
            tr0(PP.derivative(1)),
            tr0(QQ.derivative(1)),
        ),
        [1, 3, 1, 0, 1, 1, 2],
    ):
        assert deg(pol1, wa)[0] == n
    Gu = pv(tr0(G.derivative(0)))
    Jx = pv(tr0(JJ.derivative(1)))
    Da = pv(dup)
    Db = pv(dxp) - A1 * CF
    aval = sp.solve(Da, AA)[0]
    ck = sp.expand((Db + Gu / 2).subs(AA, aval))
    assert sp.degree(ck, U) == 2 and sp.degree(Da, AA) == 1
    assert sp.expand(Da).coeff(AA) == -5
    wanted = set(sp.symbols("k H CF A l T6 T11 T29 Delta T8 y28 u"))
    assert set().union(*[z.free_symbols for z in (Da, Gu, Db, Jx)]) <= wanted
    assert not aval.has(names1["T11"])
    assert sp.expand(Gu).coeff(U, 2) == 15
    assert sp.expand(Gu).coeff(names1["T11"]) == -1 / L1
    assert not ck.has(names1["T11"])
    assert ck.coeff(U, 2) == 6
    assert sp.expand(aval).coeff(U) == -3
    assert sp.expand(Jx + CF / 3 + (A1 - K) * Delta / 2) == 0
    for poly, shape in [
        (tr0(QQ), (3, 1)),
        (tr0(PP), (2, 2)),
        (tr0(JJ.derivative(0)), (3, 2)),
        (tr0(G.derivative(0)), (1, 2)),
    ]:
        for mon in poly.to_dict():
            x0 = sum(i * j for i, j in zip(mon, wa))
            assert x0 <= shape[0]
            assert 3 * x0 + mon[0] + mon[-1] <= 3 * shape[0] + shape[1]
    print("large-T cusp and Y21 pivot OK")


cusp()
