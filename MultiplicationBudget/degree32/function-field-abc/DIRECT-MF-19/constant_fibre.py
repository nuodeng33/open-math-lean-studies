"""Verify the two asymptotic regimes of CONSTANT-FIBRE.md.
Requires the adjacent division.py, python-flint 0.9 and SymPy.
"""

import sympy as sp
from division import (
    B,
    G,
    J,
    K,
    L,
    P,
    S,
    a,
    b,
    g,
    h,
    half,
    k,
    names,
    one,
    out,
    rem,
    ring,
    s3,
    solve65,
    substitute,
    tilt,
    u,
    w,
    x,
    y,
    z,
)
from flint import arb, ctx, fmpq

p, beta = x - 4 * a, y - 4 * b
T = z - 3 * a * y - 3 * b * x + 12 * a * b
Lam = k + beta * u + p * w
delta = beta * u - p * w
total = beta * u + p * w
A, D = tilt(2), tilt(1)
G = solve65(G)
tt = -half(solve65(out[4] - S[4]).subs({"t": 0}))


def fix(poly):
    return substitute(solve65(poly), t=tt)


F6 = fix(rem[6])
F5 = fix(rem[5])
J = fix(J)
Jw = fix(w * rem[3] - (h + B[15]) * rem[5])
Z = k * fix(out[0] - S[0]) - 2 * w * F6
H4 = one * fmpq(1, 4)


def bounds(po, limits):
    # Upper bounds for total L,u,w degree at each (g,K) degree.
    for m in po.to_dict():
        assert not any(m[6:10])
        assert (m[5], m[10]) in limits
        assert sum(m[2:5]) <= limits[m[5], m[10]]


def verify_bounds():
    assert w * J - u * Jw == -(h + B[15]) * G
    assert s3.derivative(10) == -T * fmpq(1, 4)
    assert Lam.derivative(2) == -T
    bounds(s3 + T * (L**2 + K * H4) - 2 * u * w, {(0, 0): 1})
    for row, m, d in ((A, u, p), (D, w, beta)):
        bounds(
            row - 2 * (g + K * H4) * m - d * L * (L**2 + 3 * K * H4),
            {(0, 0): 2, (0, 1): 0},
        )
    assert A.derivative(4).derivative(4) == 2 * one
    assert D.derivative(3).derivative(3) == 2 * (3 * b - y)
    bounds(
        P - 2 * g * k - (3 * L**2 + K * H4) * total - 8 * L * u * w,
        {(0, 0): 2, (0, 1): 0},
    )
    assert (P - 2 * g * k - (3 * L**2 + K * H4) * total - 8 * L * u * w).derivative(
        10
    ) == -B[15] * H4
    bounds(G - g * (g - 3 * L**2 - K * H4) * delta, {(1, 0): 2, (0, 1): 2, (0, 0): 4})
    for row, r, m, d in (
        (J, p * Lam - a * delta, u, p),
        (Jw, beta * Lam + b * delta, w, beta),
    ):
        tail = (
            row
            - g * (g - K * H4) * r
            + g**2 * T * m
            - K**2 * p * beta * m * fmpq(1, 32)
        )
        bounds(tail, {(1, 0): 3, (0, 1): 3, (0, 0): 5})
        assert (
            tail.derivative(5).derivative(2).derivative(2).derivative(2) == 18 * T * d
        )
    print("two complementary remainders and all growth bounds OK")


def top(po, n, weights=(1, 1, 1, 2)):
    terms = {}
    for m, c in po.to_dict().items():
        assert not any(m[6:10])
        power = (
            sum(i * j for i, j in zip(weights, m[2:6])) + 2 * m[10] - 2 * sum(m[26:])
        )
        assert power <= n
        if power == n:
            mm = list(m)
            mm[10] = 0
            idx = tuple(mm)
            terms[idx] = terms.get(idx, 0) + c
    return ring.from_dict(terms)


def chart(po, r):
    # use a,b for the original x,y and x,y for p,beta
    return substitute(
        po,
        a=(a - x) * H4,
        b=(b - y) * H4,
        x=a,
        y=b,
        z=3 * a * b * H4 + (r - 3 * H4) * x * y,
    )


def slow(po, n):
    return chart(top(po, n, (0, -2, -2, 0)), 0 * one)


def verify_tangent():
    k0 = slow(k, 0)
    A0 = slow(A, 2)
    D0 = slow(D, 2)
    assert slow(h + B[15], 0) == k0
    assert A0.derivative(2) == 3 * x * H4 and D0.derivative(2) == 3 * y * H4
    M = x * D0 - y * A0
    assert M == y * k0.derivative(12) - x * k0.derivative(13)
    assert {m[13] - m[12] for m in M.to_dict()} == {-3, -1, 1, 2, 3}
    assert M.derivative(13).derivative(13).derivative(13).subs(
        {"y": 0}
    ) == 9 * b * fmpq(1, 64)
    assert M.derivative(12).derivative(12).derivative(12) == 9 * one * fmpq(1, 16)
    assert M.derivative(names.index("s9")) == -x * H4
    assert k0.derivative(names.index("s7")) == half(one)
    assert slow(P, 0) == 2 * g * k0 + H4 * (u * y + w * x - B[15])
    assert slow(J, 2) == x * y * u * fmpq(1, 32) - x * g * k0 * H4
    assert slow(Jw, 2) == x * y * w * fmpq(1, 32) - y * g * k0 * H4 - x * k0**2 * H4
    assert slow(Z, 4) == -k0 * fmpq(1, 16)
    print("T=0 stationary sextic, 3 linear pivots, constant -1/16 OK")


def verify_fast():
    assert top(s3, 2) == 2 * u * w - T * (L**2 + H4)
    assert top(P, 3) == (3 * L**2 - 2 * g + H4) * total + 8 * L * u * w - 2 * T * L * g
    assert top(G, 5) == delta * g * (g - 3 * L**2 - H4)
    for row, m, d in ((A, u, p), (D, w, beta)):
        assert top(row, 3) == d * L * (L**2 + 3 * H4) + 2 * (g + H4) * m
    flat = 2 * (g + K * H4) * G - g * (g - 3 * L**2 - K * H4) * (beta * A - p * D)

    # reuse var["z"] as the new parameter r.
    def aligned(po, degree):
        return substitute(chart(top(po, degree), z), u=x * u, w=y * u)

    phi = aligned(flat, 6)
    monoms = set()
    for m in phi.to_dict():
        monoms.add(m[13] - m[12] + 3)
    assert monoms == {0, 2, 4, 5, 6}
    coeff = phi.derivative(13).derivative(13).derivative(13) * fmpq(1, 6)
    C = coeff.derivative(1)
    assert coeff.subs({"y": 0}) == C * b
    assert phi.derivative(12).derivative(12).derivative(12) == 24 * C
    assert not (set(C.degrees()[12:]) - {0})
    D9 = phi.derivative(names.index("s9")) // x
    assert phi.derivative(names.index("s9")) == D9 * x
    assert not any(D9.degrees()[12:])
    j0 = aligned(J, 5)
    v0 = aligned(Z, 5)
    assert not j0 % (x**2 * y) and not v0 % (x * y)
    print("balanced quartet and sextic support OK")
    return j0 // (x**2 * y), v0 // (x * y), C, D9


def root_check(j0, v0, C, D9):
    c, Z0, H = sp.symbols("c Z H")
    gamma = Z0 * (3 - 2 * Z0**2) / (4 * c * (1 - Z0**2)) - sp.Rational(1, 4)

    def evaluate(po, odd=False):
        assert not any(v for i, v in enumerate(po.degrees()) if i not in (2, 3, 5, 11))
        poly = sp.sympify(
            str(po).replace("^", "**"),
            locals={"z": c**2 / 2, "g": gamma, "L": -Z0 * H, "u": c * H / 2},
        )
        val = sp.cancel(poly / H if odd else poly)
        ans = sp.factor(val.subs(H**2, 1 / (4 * (1 - Z0**2))))
        assert not ans.has(H)
        return ans

    jc = evaluate(j0, True)
    zc = evaluate(v0, True)
    lead = evaluate(C)
    slope = evaluate(D9)
    P0 = (
        c**2 * Z0 * (3 - Z0**2)
        + 2 * Z0 * (3 - 2 * Z0**2)
        - c * (3 + 3 * Z0**2 - 2 * Z0**4)
    )
    num, den = sp.fraction(jc)
    assert sp.expand(den - 64 * (1 - Z0**2) ** 2) == 0
    jpoly = (
        8 * Z0**12
        - 36 * Z0**10
        + 78 * Z0**8
        - 159 * Z0**6
        + 90 * Z0**4
        - 99 * Z0**2
        + 18
    )
    assert (
        sp.expand(
            sp.resultant(num, P0, c)
            + 8 * Z0 * (Z0**2 - 1) ** 3 * (2 * Z0**2 - 3) * jpoly
        )
        == 0
    )
    assert sp.Poly(jpoly, Z0).count_roots(0, sp.Rational(1, 2)) == 1
    assert sp.Poly(jpoly, Z0).discriminant() != 0
    # Simple resultant root implies there is at most one common (c,Z)
    # above that Z. Locate it using the increasing quartic at fixed c.
    cl, cr = map(sp.Rational, ("1.10926384588", "1.10926384590"))
    zl, zr = map(sp.Rational, ("0.4561191789", "0.4561191791"))
    for zq, sg in ((zl, -1), (zr, 1)):
        f = sp.Poly(P0.subs(Z0, zq), c)
        assert sg * f.eval(cl) > 0 and f.count_roots(cl, cr) == 0
    for cq, sg in ((cl, 1), (cr, -1)):
        f = sp.Poly(P0.subs(c, cq), Z0)
        v = sp.Poly(num.subs(c, cq), Z0)
        lo, hi = zl, zr
        for _ in range(40):
            mid = (lo + hi) / 2
            if f.eval(mid) > 0:
                hi = mid
            else:
                lo = mid
        assert v.eval(lo) * sg > 0 and v.count_roots(lo, hi) == 0
    ctx.prec = 160

    def ball(a1, a2):
        return (arb(str(a1)) + arb(str(a2))) / 2 + arb(0, str((a2 - a1) / 2))

    cb, zb = ball(cl, cr), ball(zl, zr)

    def interval(expr):
        def polyval(expr0):
            return sum(
                arb(str(r)) * cb**i * zb**j
                for (i, j), r in sp.Poly(expr0, c, Z0).terms()
            )

        nn, dd = sp.fraction(sp.cancel(expr))
        return polyval(nn) / polyval(dd)

    assert interval(lead) < 0 and interval(slope) > 0
    assert interval(1 + Z0**2 - 2 * Z0 / c) > 0
    assert interval(c - c**2 * Z0 / 2) > 0
    assert interval(P0.diff(Z0) * num.diff(c) - P0.diff(c) * num.diff(Z0)) < 0
    mu = interval(-zc / (c - c**2 * Z0 / 2))
    assert arb("-0.01205") < mu < arb("-0.01204")
    print("unique balanced centre, signs and guards OK, coefficient", mu)


if __name__ == "__main__":
    assert __debug__
    verify_bounds()
    verify_tangent()
    root_check(*verify_fast())
