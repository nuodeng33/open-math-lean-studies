"""Collapsing B axes: limit equations and rational eliminations (SymPy)."""

import sympy as sp


def critical():
    u, w, s, e, t, b, ell, a, d, v = sp.symbols("u w s e t b ell a d v")
    c = sp.Rational
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    g = (
        (3 * u**2 * w - 2 * u**4)
        - 5 * b * u**3 * v
        - 6 * v * d * (u**2 + w)
        + ell * v**3
    )
    P = b * u**3 * (4 * u**2 - 5 * w) + d * f + 3 * ell * v**2 * (u**2 + w)
    J = (
        c(24, 7) * u**7
        - 9 * u**5 * w
        + 5 * u**3 * w**2
        + u * w**3
        + b * v * (c(33, 2) * u**6 - 17 * u**4 * w - c(9, 2) * u**2 * w**2 + w**3)
        + 8 * d * u * v * (3 * u**4 - u**2 * w - 3 * w**2)
        + ell * v**3 * (c(4, 3) * u**3 + 8 * u * w)
    )
    F = (
        t * (2 * s * e + g)
        - ell * s**3 / 3
        + P * s
        + v * f * e
        + J
        - a * (t**2 - 3 * u**6 + 7 * u**4 * w - 3 * u**2 * w**2 - w**3) / 2
    )
    R0 = (
        5 * u**3
        + 15 * u**2 * b
        + 12 * u**2 * a
        + 18 * u * d
        + 15 * u * b * a
        + c(17, 2) * u * a**2
        + 12 * d * a
        + 5 * b * a**2
        - b * s * a
        + 2 * a**3
    )
    R1 = (
        5 * u**3 * b
        + 6 * u**2 * d
        + c(15, 2) * u**2 * b * a
        + 5 * u * b * a**2
        - 3 * ell
        - d * a**2
        - e * a
        + b * a**3
    )
    R2 = 6 * u**2 - a**2 - s * a
    ds = (u**2 + u * a + a**2 / 6) / 2
    r0 = sp.factor((R0 + (u + a / 2) * R2).subs(d, ds))
    r1 = sp.factor((R1 - d * R2).subs(d, ds))
    eq = [sp.factor(F.diff(i).subs({v: 1, d: ds})) for i in (u, v, d, w, s, e, t)] + [
        r0,
        r1,
    ]
    for ss in ({u: 0, w: 1}, {u: 1}):
        pols = [z.subs(ss) for z in eq]
        variables = [sym for sym in (ell, e, b, a, s, t, w) if sym not in ss]
        assert list(sp.groebner(pols, *variables, order="grevlex")) == [1]
    print("both nonzero (u,w) charts: unit ideals over QQ")
    conditions = [z.subs({a: 1, u: 0, w: 0}) for z in eq]
    gb = sp.groebner(conditions, t, ell, e, s, b, domain=sp.QQ)
    for g0 in (
        t,
        ell,
        s * (s - 6) * (s - 5),
        b - (e - s / 12),
        s * e,
        2 * e + (s - 5) * (s - 6) / 30,
    ):
        # The zero set is sufficient. The residual ideal itself need not be reduced.
        assert gb.reduce(g0**2)[1] == 0
    print("alpha chart: only (s,e)=(0,-1/2),(6,0),(5,0)")


def secondary():
    u, w, s, e, t, r, a, x = sp.symbols("u w s e t r a x")
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    F = (
        -(s**3) / 3
        + 3 * s * x * x * (u**2 + w)
        + e * x * (f - 5 * r * u * x**2)
        + 4 * u**3 * x**3 / 3
        + 8 * u * w * x**3
        + 11 * r * x**5 / 10
        + t * (2 * s * e + x**3)
    )
    eq = [
        sp.factor(F.diff(k).subs({x: 1, s: a / 6, e: -3 / a})).as_numer_denom()[0]
        for k in [u, w, s, e, x]
    ]
    assert list(sp.groebner([k.subs(a, 1) for k in eq], u, w, t, r)) == [1]
    z, c = sp.symbols("z c")
    G = (
        x * e * f
        + 2 * s * e * t
        + z
        * (
            sp.Rational(4, 3) * u**3 * x**3
            + 3 * (u**2 + w) * x**2 * s
            + 8 * u * w * x**3
            + x**3 * t
            - s**3 / 3
        )
        + c * (-5 * u * e * x**3 + sp.Rational(11, 10) * z * x**5)
    )
    pols = [
        G.diff(k).subs({x: 1, e: -sp.Rational(1, 2), z: 1, s: 1})
        for k in (x, u, w, s, e)
    ]
    assert list(sp.groebner(pols, w, u, t, c)) == [1]
    print("large e and final alpha blow-up: unit ideals over QQ")


if __name__ == "__main__":
    secondary()
    critical()
