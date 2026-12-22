"""Exact high-slot obstructions in the regular and singular bounded charts."""

import sympy as sp

from ninth44_obstruction import B, add, product, zero


def shared(which):
    h, v, b, j, k = sp.symbols("h v b j k")
    if which == 1:
        h = sp.Integer(0)
    if which == 2:
        v = sp.Integer(0)
    T = {12: 1, 10: -h / 3, 9: -v / 3, 7: -h * v / 3, 6: b, 5: j, 3: k}
    H = {8: 1, 6: h, 5: v, 3: 7 * h * v / 3}
    a, r, u, l, d, e, p, q = sp.symbols("a r u l d e p q")
    coef = -(1 + 4 * a) / 3
    D = {4: a, 2: coef * h, 1: coef * v}
    Q = add((1, H), (1, {4: r, 2: u, 1: l}))
    P = add((1, T), (d, H), (1, {4: e, 2: p, 1: q}))
    F = add(
        (1, product(D, Q)), (1 - a, T), (sp.Symbol("f"), H), (1, {4: sp.Symbol("w")})
    )
    G = add((1, product(P, Q)), (sp.Symbol("g"), T))
    Y = product(F, G)
    zero(Y[32] - 1)
    for i in (31, 30, 29):
        zero(Y[i])
    zero(Y[27] + 5 * h * v / 9)
    if which:
        if which == 1:
            w, s, t, slot = v, u, sp.Integer(1), 26
        else:
            w, s, t, slot = h, l, B, 25
        repl = {
            (b if which == 1 else j): 2 * t * w * w / 9 - s / 3,
            k: 4 * s * w / 9 - 14 * t * w**3 / 81,
        }
        low = sp.factor(Y[slot].subs(repl))
        lower = sp.factor(Y[23].subs(repl))
        zero(9 * low - ((12 * a + 3) * s - (14 * a + 6) * t * w * w))
        zero(81 * lower + w * ((72 * a + 63) * s + (70 * a + 10) * t * w * w))
        quad = 154 * a * a + 137 * a + 34
        zero(sp.resultant(low, lower, s) + 4 * t * w**3 * quad / 243)
        assert sp.discriminant(quad, a) == -2175


def flat():
    u, l, p, q = sp.symbols("u l p q")
    f, s, t, g, c, phi0 = sp.symbols("f s t g c phi0")
    r, e, i0, i1, g2 = sp.symbols("r e i0 i1 g2")
    b1, b2, b3 = sp.symbols("b1 b2 b3")
    # M = barM + c Lambda. N = e barM + r Lambda.
    L = {2: u, 1: l}
    bar = {2: p, 1: q}
    M = add((1, bar), (c, L))
    N = add((e, bar), (r, L))
    phi = add((1, {0: phi0}), (-1, M), (-2 * (f - s) / 3, L))
    num = {0: b1, 1: b2, 2: b3}
    z = {4: 1}
    F = add((1, {12: 1, 8: f, 4: g}), (-sp.Rational(2, 3), product(z, L)), (1, phi))
    G = add(
        (1, {20: 1, 16: s, 12: t, 8: g2, 4: i1, 0: i0}),
        (sp.Rational(2, 3), product({12: 1}, L)),
        (1, product({8: 1}, M)),
        (1, product(z, N)),
        (-sp.Rational(1, 3), product(z, L, L)),
        (1, product(bar, L)),
        (1, num),
    )
    Y = product(F, G)
    for a in (21, 22, 23):
        zero(Y[a])
    zero(Y[19] + 14 * u * l / 9)
    zero(Y[15].subs(l, 0) + u * q / 3)
    zero(Y[15].subs(u, 0) + l * p / 3)
    zero(Y[17].subs({l: 0, q: 0}) + 7 * B * u * u / 9)
    zero(Y[18].subs({u: 0, p: 0}) + 7 * l * l / 9)
    zero(Y[13].subs({l: 0, q: 0, B: 0}) - b2)
    zero(Y[11].subs({u: 0, l: 0}) + 2 * p * q)
    for i, a, b in ((13, q, b2), (14, p, b3)):
        zero(Y[i].subs({u: 0, l: 0}) - b - (f * e + g - t) * a)


def parity():
    h, m, d, q, r, u, f, g = sp.symbols("h m d q r u f g")
    F = {i: sp.Symbol(f"f{i}") for i in range(0, 12, 2)}
    G = {i: sp.Symbol(f"g{i}") for i in range(0, 20, 2)}
    F.update({12: 1, 10: -2 * h / 3, 5: -m * d * q, 3: -7 * m * d * q * h / 3, 1: f})
    G.update({20: 1, 18: 2 * h / 3, 9: q, 7: q * h, 5: q * r, 3: q * u, 1: g})
    zero(product(F, G)[25].subs(B, 0) + m * d * q)
    F[5] = F[3] = sp.Integer(0)
    Y = product(F, G)
    zero(Y[21].subs(B, 0) - f - q)
    zero(Y[19].subs({B: 0, f: -q}) + q * h / 3)
    zero(Y[13].subs({B: 0, f: 0, q: 0}) - g)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for i in range(3):
        shared(i)
    flat()
    parity()
    print("shared factor: slot 27, both resultant identities and discriminant -2175")
    print("flat prefix: mixed coefficients in Z^5 and the remaining cubic projections")

    print("even quartic: odd rows 25, 21, 19 and 13 checked")
