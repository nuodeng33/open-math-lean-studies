"""Necessary inequalities for misses of the two simplified square limits.

The only sibling module required is quartic_windows32.py.
"""

from math import comb

import sympy as sp

import quartic_windows32 as base

r = sp.Rational
A, B, D, b, c, w, x, y, z, d, l = sp.symbols("A B D b c w x y z d l", real=True)
p0 = 2 * b
m0 = 2 * c + 3 * A
mu = 2 * c - A + b**2 / 3
L = 3 * d + p0
labels = [
    p0,
    m0,
    w + 2 * A * b + 3 * B,
    x + 2 * A * c + 2 * B * b + 3 * D,
    y + 2 * B * c + 2 * D * b,
    z + 2 * D * c,
    B**2 + 2 * A * D,
    2 * A * B,
    A**2 + 2 * D,
    2 * B,
    2 * A,
]
# P^2 has coefficient 2AB in degree three. The term 2BD is a free readout.
square = l**4 + A * l * l + B * l + D
third = 2 * square * (3 * l * l / 2 + b * l + c) + w * l**3 + x * l * l + y * l + z


def check_labels(system):
    assert [sp.expand(third).coeff(l, i) for i in range(5, -1, -1)] == labels[:6]
    assert [sp.expand(square**2).coeff(l, i) for i in range(2, 7)] == labels[6:]
    assert sp.expand(m0 + p0**2 / 12 - 2 * labels[-1] - mu) == 0
    assert sp.expand(12 * ((d**2 * 3 / 4 + b * d + A - 2 * c) - (L**2 / 12 - mu))) == 0
    vals = dict(
        zip(
            ["p", "w", "h", "j", "k", "y2", "y3", "y4", "y5", "y6"],
            [p0, *labels[2:]],
            strict=True,
        )
    )
    vals.update(a=mu, L=L)

    def substitute(f):
        return sp.expand(
            sum(
                sp.Rational(str(t))
                * sp.prod(
                    vals[v] ** int(s)
                    for v, s in zip(base.names, powers, strict=True)
                    if s
                )
                for powers, t in base.on_conic(f).terms()
            )
        )

    Delta, S, K, Phi = map(substitute, system[3:7])
    print("Square, remainder and conic labels checked")
    return Delta, S, sp.cancel(K / L**3), Phi


def signs(f):
    """Bernstein controls certify strict positivity on [0,1/24]."""
    p = sp.Poly(f, w, domain=sp.QQ)
    n = p.degree()
    controls = [
        sum(p.nth(i) * comb(j, i) / (24**i * comb(n, i)) for i in range(j + 1))
        for j in range(n + 1)
    ]
    assert min(controls) > 0
    return n, int(1000 * min(controls))


def positive_case(polys):
    rr = sp.Symbol("r", positive=True)
    eq = [
        sp.factor(g.subs({A: 0, B: 0, b: 0, w: 0, x: 0, y: 0, D: rr * c**2}))
        for g in polys
    ]
    Delta, S, K, Phi = eq
    assert not sp.expand(
        Delta - d**2 * (7 * d**4 - 40 * c * d**2 + 64 * c**2 - 48 * rr * c**2) / 16
    )
    assert (
        sp.simplify(
            Delta.subs(d, sp.sqrt(20 * c / 7)) - 60 * c**3 * (1 / r(7) - rr) / 7
        )
        == 0
    )

    def at_four(f):
        return sp.factor(f.subs(d, 2 * sp.sqrt(c)))

    assert not sp.expand(at_four(Delta) - 4 * c**3 * (1 - 3 * rr))
    assert not sp.expand(at_four(K) - c**3 * (28 - 9 * rr) / 27)
    assert not sp.expand(
        2 * (at_four(S) / c**2 + at_four(Phi) / (432 * c**3)) - (28 + 33 * rr) / 27
    )
    assert not sp.expand(
        (28 - 9 * rr) ** 2
        - (28 + 33 * rr) ** 2 * (1 - 3 * rr)
        - 27 * rr**2 * (168 + 121 * rr)
    )
    print("D>0: D/c^2 <= 1/7 and positive lower endpoint checked")


def moment_case(polys):
    Delta, Sto, Kto, Phi = [
        sp.factor(g.subs({A: 0, B: 0, D: 0, b: 0, c: r(1, 4)})) for g in polys
    ]
    t = sp.sqrt(r(2, 3))
    dt = sp.expand(Delta.subs(d, -t))
    pt = sp.expand(Phi.subs(d, -t))
    assert not sp.expand(dt - (r(1, 54) + w * w + 2 * x - 2 * t * w / 3 - 6 * t * y))
    assert not sp.expand(pt - 2 * dt - (-r(17, 9) + 14 * t * w - 12 * x + 6 * w * w))
    assert 2 * t / 3 - 1 / (12 * t) == 13 * t / 24
    for q0 in (r(1, 21), r(1, 3)):
        assert r(1, 54) + q0**2 - 13 * t * q0 / 24 < 0
    assert (14 * t - r(17, 3)) / 12 > r(2, 5)
    v = w / 2 + r(2, 5)
    bound = sp.Poly(
        sp.expand(r(1, 54) + w * w + 2 * w * v - 12 * r(4, 5) * w * v**2).subs(
            w, w + r(1, 3)
        ),
        w,
    )
    assert all(a < 0 for a in bound.all_coeffs())
    assert 1 / r(21) + r(4, 9) < 2 * t / 3 and (6 * t - r(9, 8)) * 54 > 200
    assert 21 * 200 * 2 > 90**2
    print("Negative turn forces w<1/21, y<1/200, |x|<1/90")

    a = sp.Symbol("a", real=True)
    N = 1 + 2 * a + 4 * a * a + (8 - 16 * a) * w + 48 * x + 96 * y + 16 * w * w
    S = (1 + a) ** 2 + 2 * w + 4 * x
    P = -10 - 8 * a - a * a - (20 + 2 * a) * w - 12 * x + 12 * y + 8 * w * w
    K = (
        7
        + 18 * a
        + 33 * a * a
        + 4 * a**3
        + (42 - 84 * a) * w
        + (252 + 72 * a) * x
        + 360 * y
        + (72 - 48 * a) * w * w
        + 288 * w * y
        + 64 * w**3
    )
    physical = {a: 1 - 1 / d**2, w: w / d**3, x: x / d**4, y: y / d**5}
    for f, G in [
        (N, 16 * Delta / d**6),
        (S, 8 * Sto / d**4),
        (P, Phi / d**6),
        (K, 432 * Kto / d**6),
    ]:
        assert not sp.cancel(f.subs(physical) - G)
    q = 1 + 2 * w
    r0 = (q * q - 1) / 2
    N1, S1, P1, K1 = [sp.expand(f.subs(a, r0)) for f in (N, S, P, K)]
    T = sp.expand(27 * S1 + 2 * q * P1)
    W = r(1, 24)
    assert (W**2 / (1 - 2 * W - 2 * W**2) ** 3) > r(1, 21**2)
    assert (1 - 2 * W - 2 * W**2) ** (-3) < r(4, 3)
    assert N1.subs({w: 0, y: 0, x: -r(1, 90)}) > 0
    assert K1.subs({w: W, x: r(1, 90), y: r(1, 200)}) < 16
    assert 2 * r(13, 12) ** 2 * 16 * r(4, 3) < 52
    assert signs(K1.subs({x: -r(1, 90), y: 0}))
    assert signs(T.subs({x: -r(1, 90), y: 0}))
    diff = sp.Poly(sp.expand((q * K1) ** 2 - N1 * T**2) / 1728, x, y)
    cf = diff.coeff_monomial
    p = sp.cancel(cf((0, 0)) / w**4)
    q0 = sp.cancel(cf((1, 0)) / w**2)
    u = sp.cancel(cf((0, 1)) / w)
    v, dd, e, f, g, h, i = (
        cf(mon) for mon in ((2, 0), (3, 0), (1, 1), (2, 1), (1, 2), (0, 2), (0, 3))
    )
    assert not sp.expand(
        diff.as_expr()
        - (
            p * w**4
            + q0 * w * w * x
            + u * w * y
            + (v + dd * x) * x * x
            + (e + f * x + g * y) * x * y
            + (h + i * y) * y * y
        )
    )
    p -= r(1, 4)
    aa = 2 * u + v - r(1, 4)
    hh = h + i / 200 - r(1, 4)
    tests = [
        p,
        u,
        -dd,
        -f,
        -g,
        -i,
        hh,
        e + f / 90 + g / 200,
        4 * p * (aa + dd / 90) - q0**2,
        4 * p * hh * aa - hh * q0**2 - p * e**2,
        2 * f * (e - f / 90) - 4 * hh * dd,
    ]
    print("Positive Bernstein controls (degree, floor(1000 * minimum)):")
    print(*map(signs, tests))
    # The reflected extremal upper test uses 1/2 < u_* < 3/5.
    assert r(11, 8) ** 3 < r(21, 12) ** 2 and r(11, 8) ** 5 < r(200, 80) ** 2
    assert 422**2 < 8 * 65 * 343
    assert 68 - 90 * r(1, 12) - 288 * r(1, 80) + 29 >= 85
    assert 20**2 * r(8, 11) ** 3 > 12**2 and 17**2 * r(8, 11) > 12**2
    print("Tilted lower and reflected upper test checked")


def endpoint(system):
    # With z=(3-s-8*x*s^2)/(48*s^3), s=w/(16y), both tests can fail.
    s = r(5, 2)
    w0, x0, y0, z0 = r(1, 100), 0, r(1, 4000), r(1, 1500)
    assert s == w0 / (16 * y0) and w0 * y0 > 2 * x0**2
    assert not (r(3, 16) - s / 16 - x0 * s * s / 2 - 3 * z0 * s**3)
    vals = [0, r(1, 2), w0, x0, y0, z0, 0, 0, 0, 0, 0]
    assert not base.has_real_solution(system, [base.Q(str(v)) for v in vals])
    # Lower and upper bounds on s.
    a = r(7, 5)
    assert (3 - a - 8 * a * a / 90) / (48 * a**3) > r(76, 8000)
    assert 24**2 * 2 * a**3 > 36**2
    for v in (r(7, 2), r(16)):
        assert 1 - 3 / v > sp.sqrt(2 * v) / 21
    assert r(9, 1024) * r(16, 13) ** 3 < r(1, 52)
    print("P(w/(16y))=0 and neither limit chart: w=1/100, y=1/4000, z=1/1500")


def infinity(system):
    # At d=1, all labels of lower weight zero, q=+/-sqrt(3)/2.
    # Retain both signs of the quadratic root Z=+/-sqrt(7)/4.
    _, F, _, Delta, _, _, _, _, H0, _, _, cols, _ = system
    q, a = base.q, base.a
    one, zero = base.one, base.zero
    point = dict.fromkeys(base.names, zero)
    point.update(L=3 * one, q=q / 2, e=(7 + q * q) / 12)
    assert base.sub(Delta, **point) == (q**4 - q * q + 1) / 16
    b0 = (a / 4 - base.sub(base.cf(F, "b"), **point)) / 3
    c0 = q * q * b0 / 2 + base.sub(H0, **point)
    # q here is twice the conic variable, hence its reciprocal is q/3.
    point.update(b=b0, c=q * c0 / 3)

    def red(f):
        out = zero
        for ex, v in f.terms():
            i, j = (int(ex[base.idv[k]]) for k in ("q", "a"))
            assert i + j == sum(ex)
            out += q ** (i % 2) * a ** (j % 2) * (3 ** (i // 2)) * (7 ** (j // 2)) * v
        return out

    gd, gm, gn, gv = cols
    vals = {0: one}
    for col in (gd, [zero, *gd], gm, [zero, *gm], [zero, zero, *gm], gn, gv):
        new = {}
        row = [red(base.sub(f, **point)) for f in col]
        for mask, num in vals.items():
            for i, y in enumerate(row[1:8]):
                if y and not mask & (1 << i):
                    key = mask | (1 << i)
                    new[key] = red(
                        new.get(key, zero)
                        + (-1) ** ((mask >> (i + 1)).bit_count()) * num * y
                    )
        vals = new
    v = vals[127]
    m = red(v * base.sub(v, a=-a))
    n = red(m * base.sub(m, q=-q))
    assert n and not any(any(mm) for mm in n.monoms())
    print("B transverse determinant norm at infinity:", n)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    system = base.eliminate()
    polys = check_labels(system)
    positive_case(polys)
    moment_case(polys)
    endpoint(system)
    infinity(system)
    print("PASS")


if __name__ == "__main__":
    main()
