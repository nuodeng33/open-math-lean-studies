"""Two real pairs over arbitrary 26 actual slots, using q at positive infinity."""

from functools import reduce
from operator import mul

import sympy as sp
from common_projection import make_rows, nu
from fourteen import U, W, ctx
from sheet_degree import transform

if not __debug__:
    raise RuntimeError("Use assertions.")

u, w, z, g, n, r, c, x = sp.symbols("u w z g n r c x")
p, beta, a = sp.symbols("p beta a")
powers = {0: 2, 1: 1, 2: 1, 3: 1, 4: 2, 42: 3}
allow = {15: 3, 14: 4, 13: 4, 12: 5, 11: 4, 10: 5, 9: 5, 8: 6, 7: 5, 6: 6, 5: 6, 3: 6}
moving = {7: 4, **{19 + j: k - 2 for j, k in allow.items()}}


def initial(row, d):
    selected = {}
    for m, coef in row.to_dict().items():
        wd = sum(m[i] * k for i, k in powers.items())
        wm = sum(m[i] * k for i, k in moving.items())
        assert wd + wm <= d
        if wd == d:
            assert not wm
            selected[m] = coef
    top = transform(ctx.from_dict(selected))
    subs = {
        0: 1,
        1: p * u,
        2: beta * w,
        3: z,
        4: g,
        5: c * beta,
        6: a,
        42: n,
        43: p * beta * r,
        44: beta,
        45: p,
    }
    assert all(not d0 or i in subs for i, d0 in enumerate(top.degrees()))
    return sp.expand(
        sum(
            sp.Rational(int(coef.p), int(coef.q))
            * reduce(mul, (val ** m[i] for i, val in subs.items()), 1)
            for m, coef in top.to_dict().items()
        )
    )


def equations():
    f, _, _, _, p5, p3, _, _, k, C, E, F, Z, _, _ = make_rows(details=True)
    p6 = 2 * W * (C[6] + 2 * nu * F[6] - Z[6] * E[8]) - k * E[8]
    rows = [
        U * W - f,
        C[12] + 2 * nu * F[12],
        E[9],
        E[7],
        p5,
        p6,
        p3,
        C[10] + 2 * nu * F[10],
    ]
    top = [initial(f0, d) for f0, d in zip(rows, (2, 3, 3, 3, 5, 5, 5, 3), strict=True)]
    assert top[0] == sp.expand(p * beta * (u * w - r * (z * z + sp.Rational(1, 4)) / 2))
    assert top[1] == -2 * z * g + z + 2 * n

    def sub(i):
        return sp.expand(top[i].subs(n, z * (g - sp.Rational(1, 2))))

    e9, e10 = sub(2) / beta, sub(7) / p
    e7 = (sub(3) - 2 * a * sub(2)) / (p * beta)
    y5, y6, y3 = sub(4) / (p * beta), sub(5) / (p * beta), sub(6) / (p * beta**2)
    e9, e10, e7, y5, y6, y3 = map(sp.cancel, (e9, e10, e7, y5, y6, y3))
    assert not any(f0.free_symbols & {p, beta, a} for f0 in (e9, e10, e7, y5, y6, y3))
    X = 2 * g - 1 - 2 * z**2
    Y = z * (z**2 + sp.Rational(3, 4))
    assert sp.expand(e9 - X * w - Y) == sp.expand(e10 - X * u - Y) == 0
    assert (
        sp.expand(
            e7
            - 2 * c * e10
            - 2 * g * r * z
            - 2 * z**3
            + 3 * z * z * (u + w)
            - 4 * z * u * w
            - 3 * z / 2
            + 3 * (u + w) / 4
        )
        == 0
    )
    assert (
        sp.expand(y5 - y6 + (u - w) * (4 * g**2 + 4 * g * z**2 - g + 4 * z**2) / 2) == 0
    )
    return e9, e10, e7, y5, y6, y3


def solve(row, var):
    z0 = sp.cancel(row)
    assert not sp.cancel(z0.diff(var, 2))
    return sp.factor(-z0.subs(var, 0) / z0.diff(var))


def check():
    e9, e10, e7, y5, _, y3 = equations()
    X = g * (1 - 4 * g) / (4 * (1 + g))
    # Reduction in Q(g)[z]/(z^2-X). Each divisor below is nonzero
    # on the final intervals, as checked using exact polynomial root counts.
    denoms = []

    def ev(f):
        b0, d0 = sp.fraction(sp.cancel(f))
        b0, d0 = [sp.factor(sp.rem(h, z * z - X, z)) for h in (b0, d0)]
        denoms.append(d0)
        return sp.factor(b0 / d0)

    w0 = ev(solve(e9, w))
    r0 = 8 * u * w0 / (4 * X + 1)
    y5a = y5.subs({w: w0, r: r0})
    u0 = ev(solve(y5a, u))
    r0 = ev(r0.subs(u, u0))
    e7a = e7.subs({w: w0, r: r0, u: u0})
    c0 = ev(solve(e7a, c))
    sub = {u: u0, w: w0, r: r0, c: c0}
    end = ev(y3.subs(sub))
    ten = ev(e10.subs(sub))
    for eq in (e9, e7, y5, u * w - r * (z * z + sp.Rational(1, 4)) / 2):
        assert ev(eq.subs(sub)) == 0
    poly = sp.Poly(
        4096 * g**12
        - 59392 * g**11
        - 120832 * g**10
        + 49408 * g**9
        + 57728 * g**8
        - 29312 * g**7
        + 4576 * g**6
        + 11200 * g**5
        - 2872 * g**4
        - 792 * g**3
        + 262 * g**2
        - 27 * g
        + 2,
        g,
    )
    factor = sp.factor(end / (z * poly.as_expr()))
    assert factor.free_symbols <= {g}
    k = ev(r0 * z - u0 - w0)
    checks = [
        g + 1,
        X,
        r0,
        2 - r0,
        r0 - sp.Rational(3, 4),
        c0,
        1 + 4 * c0,
        k,
        r0**2 / 4 + (r0 * z + k) ** 2,
        ev(r0**2 * (X + sp.Rational(1, 4)) + r0 * z * k),
        u0,
        w0,
        factor,
        ten,
        2 * g - 1 - 2 * X,
        ev(y5a.diff(u)),
        ev(e7a.diff(c)),
        ev(((1 + 4 * c0) * ten / (r0 - sp.Rational(3, 4))) ** 2) - 25,
    ]

    # All these rational functions are even or odd in z.
    def reduce_sign(f):
        f = sp.cancel(f)
        if z in f.free_symbols:
            f = sp.factor(f / z)
        assert f.free_symbols <= {g}
        return [sp.Poly(b, g) for b in sp.fraction(f)]

    # Use reduced z^2 in the strictly positive guard first.
    checks[8] = ev(checks[8])
    parts = [reduce_sign(f) for f in checks + denoms]
    assert poly.gcd(poly.diff()).degree() == 0
    assert poly.count_roots(-sp.oo, -1) == poly.count_roots(0, sp.Rational(1, 4)) == 1
    for l, h, pattern in [
        (-1887, -1886, (1, 1, -1, 1, 1, -1, -1)),
        (189, 190, (1, 1, -1, -1, -1, 1, -1)),
    ]:
        lo, hi = sp.Rational(l, 1000), sp.Rational(h, 1000)
        assert poly.count_roots(lo, hi) == 1
        for pair in parts:
            for f0 in pair:
                assert not f0.count_roots(lo, hi)
        signs = [sp.sign(num.eval(lo) * den.eval(lo)) for num, den in parts]
        assert tuple(signs[j] for j in (2, 3, 4, 5, 6, 9, 13)) == pattern
        assert signs[7] == -1 and signs[10] == signs[11] == 1
        assert signs[8] == 1
        assert signs[17] == (1 if l < 0 else -1)
        print(
            "g interval", lo, hi, "sign r, 2-r, r-3/4, c, 1+4c, guard, E10/z:", pattern
        )
    print(
        "All scaled row weights, triangular pivots, both guards and simple roots verified."
    )


if __name__ == "__main__":
    check()
