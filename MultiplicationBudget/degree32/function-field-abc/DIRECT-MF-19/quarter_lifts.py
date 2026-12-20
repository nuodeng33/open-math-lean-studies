"""Exact pole charts over d=0, from the pinned seven equations."""

from functools import lru_cache

import sympy as sp
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

upstream()
from a_uniform_axis import E, G, U, V, delta, eps, o, p, q, r, sub, v, zz

S, X = v[20], v[21]
J = v[18] - 3 * S * X / 4
phys = {i: 23 - i for i in range(7, 22)}
hh, dh = [o], [zz]
for i in range(1, 14):
    hh.append(
        (
            (zz if i == 1 else v[23 - i])
            - sum((hh[j] * hh[i - j] for j in range(1, i)), zz)
        )
        / 2
    )
    dh.append(
        (
            -(o if i == 1 else v[35 - i])
            - 2 * sum((hh[j] * dh[i - j] for j in range(1, i)), zz)
        )
        / 2
    )
A = -2 * hh[9]
S7 = v[14] + A
D, C = [sub(h, {14: S7}) for h in hh[10:12]]
F = dh[9]  # R slots here hold ratios to tau.
assert not S7.derivative(14) and not F.derivative(14)


def series(rows, wt, order, initials):
    """Use one constant inverse at each degree. Recheck the full substitution."""
    ids = tuple(initials)
    centre = {**initials, **{j: zz for j in wt}}

    def value(h):
        a = sub(h, centre)
        assert not a or not any(a.degrees())
        return sp.Rational(str(a))

    mat = sp.Matrix([[value(f.derivative(j)) for j in ids] for f in rows[: len(ids)]])
    inv = [[o * int(c.p) / int(c.q) for c in row] for row in mat.inv().tolist()]
    blocks = []
    for f in rows:
        groups = {}
        for powers, c in f.to_dict().items():
            m = list(map(int, powers))
            d = sum(m[j] * w for j, w in wt.items())
            if d > order:
                continue
            slot = tuple(m[j] for j in ids), d
            for j in ids:
                m[j] = 0
            groups.setdefault(slot, {})[tuple(m)] = c
        blocks.append([(e, d, V.from_dict(g)) for (e, d), g in groups.items()])
    xs = [[val] + [zz] * order for val in initials.values()]

    @lru_cache(None)
    def prod(e, n):
        if not any(e):
            return zz if n else o
        i = next(i for i, a in enumerate(e) if a)
        red = tuple(a - int(i == j) for j, a in enumerate(e))
        return sum((xs[i][k] * prod(red, n - k) for k in range(n + 1)), zz)

    def coef(row, n):
        return sum((c * prod(e, n - d) for e, d, c in row if d <= n), zz)

    ys = [[zz] * (order + 1) for _ in rows]
    for n in range(order + 1):
        if n:
            rhs = [coef(blocks[i], n) for i in range(len(ids))]
            for i in range(len(ids)):
                xs[i][n] = -sum((c * h for c, h in zip(inv[i], rhs)), zz)
            prod.cache_clear()
        for i, row in enumerate(blocks):
            ys[i][n] = coef(row, n)
            assert (i >= len(ids) and n) or not ys[i][n]
    return xs, ys


def quartic(linear):
    if linear:
        a, b, pp, qq = (X - p) / 4, o, p, S - 4
    else:
        a, b, pp, qq = o, (S - q) / 4, X - 4, q
    rows = [sub(f, {3: o, 5: b, 6: a}) for f in E]
    n = 2 * G * (G + 1) - delta * (G - 4) / 2
    h = (2 * G - 2 - delta) * rows[5] - n * (pp * rows[2] - qq * rows[1])
    assert not h.subs({0: 0})
    f5 = h // eps
    assert eps * f5 == h
    return [*rows[:3], f5, *rows[3:]]


def linear_axis():
    # Keep all R_j/j<15 independent, scaled by eps^3/delta.
    wt = {**phys, 0: 5, 37: 5, 35: 15, **{j: 51 - j for j in range(22, 34)}}
    (u, _w, z, _g), ys = series(
        quartic(True), wt, 20, {1: zz, 2: -2 * o, 34: zz, 4: zz}
    )
    a, b, h = ys[4], ys[5], ys[8]
    assert not any(u[:5] + z[:5]) and u[5] == p / 2 - eps and z[5] == J - p
    assert not any(a[:14] + a[15:20] + b[:20] + h[:20])
    assert a[14] == eps * A
    assert sub(h[20], {37: J}) == 8 * eps * (eps * D - delta)
    cut = {37: J, 14: S7, 35: eps * D}
    assert sub(b[20], cut) == -eps * (5 * eps - 3 * J) * D
    assert sub(a[20], cut) == -eps * (3 * eps + 2 * J) * D
    print("Linear axis: d ~ (76/5) J D rho^6.")


def quadratic_axis():
    wt = {**phys, 0: 2, 38: 5, 35: 10, 4: 10, **{j: 47 - j for j in range(22, 34)}}
    shift = G - eps * (1 - eps) * (4 * v[19] - X**2) / 8
    rows = [sub(f, {4: shift}) for f in quartic(False)]
    (_u, w, z), ys = series(rows, wt, 15, {1: -2 * o, 2: zz, 34: zz})
    h, a, b, c = ys[3], ys[4], ys[5], ys[7]
    assert not any(w[:5] + z[:5]) and w[5] == eps * S / 4 + q / 2 and z[5] == J - q
    assert not any(h[:13] + a[:11] + [a[12], a[14]] + b[:15] + c[:15])
    assert a[13] == -2 * eps**2 * A
    assert a[11] == eps * A
    g0 = -(4 * v[17] - S**2) * eps**2 / 8
    assert sub(c[15], {38: J}) == -2 * eps * S * (G - g0)
    cut = {38: J, 4: g0, 14: S7}
    assert sub(h[13], cut) == -16 * eps * C - 4 * S * delta
    assert sub(b[15], cut) == delta * (12 * J + 5 * eps * S) / 4
    assert sub(a[15], cut) == -4 * eps**2 * C - 2 * J * delta - eps * S * delta / 4
    print("Quadratic axis: d ~ -(304/5) J C t^2.")


def small_quadratic():
    # In this chart slot p stands for (L-1/2)/t, q for Q, v[5] for Z.
    x = p - o / 2
    z = v[5]
    inc = (
        (1 + 2 * x) * (U + 1 + 2 * x)
        + 4 * G
        - z
        - x * (2 * x + 1) * X / 2
        + (x - o / 2) * (v[19] - X**2 / 4)
        + (x + o / 2) * v[33] * q
    )
    args = {
        0: o,
        3: o + x,
        5: (S - q) / 4,
        6: o,
        **{j: r * v[j] for j in range(22, 34)},
    }
    rows = [sub(h, args) for h in E[:7]]
    wt = {**phys, 5: 6, 35: 14, 37: 2, 38: 3, **{j: 34 - j for j in range(22, 34)}}
    (u, w, t, _g), ys = series(
        [*rows[:3], inc, *rows[3:]], wt, 13, {1: zz, 2: zz, 34: zz, 4: zz}
    )
    assert t[3] == q / 2 and w[3] == (S - 2 * q) / 4 and u[2] == -2 * p - X / 4
    a, b, c, h = ys[4:]
    P = [i + 2 * j for i, j in zip(c, h)]
    assert not any(a[:9] + b[:9] + c[:9] + h[:9])
    assert P[9].derivative(5) == S / 8 and not P[9].derivative(14)
    z0 = -8 * (P[9].subs({5: 0}) // S)
    assert not sub(P[9], {5: z0})
    assert sub(a[9], {5: z0}) == A / 4
    cut = {5: z0, 14: S7}
    assert not any(sub(f[j], cut) for f in [a, b, c, h] for j in [9, 10, 12])
    z1 = -8 * (sub(P[11], cut) // S)
    s1 = 4 * (sub(a[11], cut) - q * z1 / 8)
    assert sub(P[11], cut) + z1 * S / 8 == zz
    assert sub(s1, {38: S}) == 8 * C - 4 * S * F
    for row, alpha, target in [
        (
            b,
            -3 * q / 2 + S,
            C * (3 * q - 2 * S) * (p + X / 8) + S * D * (5 * q - 2 * S) / 8,
        ),
        (c, 2 * q - S, -4 * C * (q - S) * (p + X / 8)),
    ]:
        h0 = 2 * S if row is b else S
        rem = [h0 * row[j] - alpha * P[j] for j in range(14)]
        assert not rem[9]
        assert not sub(rem[11], cut)
        out = sub(
            rem[13] + rem[11].derivative(5) * z1 + rem[11].derivative(14) * s1, cut
        )
        assert out == target
    print("Small quadratic branch: d ~ 16 (S F - 2 C) t.")


def finite():
    g, k = v[39], v[36]
    r0 = J + p * q / 4
    args = {
        5: (S - q) / 4,
        6: (X - p) / 4,
        3: o,
        **{i: r * v[i] for i in range(22, 34)},
    }
    rows = [sub(h, args) for h in E[:7]]
    base = {0: zz, 1: p / 2, 2: q / 2, 4: zz, 34: r0, 35: zz}
    g1 = -(4 * v[19] - X**2) / 8 + g
    u1 = (sub(rows[1].derivative(0), base) + g1 * p) / 2
    w1 = (sub(rows[2].derivative(0), base) + g1 * q) / 2
    r1 = -sub(rows[0].derivative(0), base) - u1 * q - w1 * p

    def dot(f):
        return (
            f.derivative(0)
            + u1 * f.derivative(1)
            + w1 * f.derivative(2)
            + g1 * f.derivative(4)
            + r1 * f.derivative(34)
        )

    assert not any(sub(f, base) for f in rows)
    assert [sub(dot(f), base) for f in rows] == [zz] * 3 + [A + r0 * g, r0 * g, zz, zz]
    f3 = rows[3] - rows[4] - q * rows[1] / 2 - p * rows[2] / 2
    assert all(
        not sub(f.derivative(i), base)
        for f in (f3, *rows[4:])
        for i in [1, 2, 4, 34]
        if f is not rows[4] or i != 4
    )

    def second(f):
        return sub(sub(dot(dot(f)) / 2 + k * f.derivative(35), base), {14: S7})

    y, b, c, d = [second(f) for f in (f3, *rows[4:])]
    std = {39: 0, 36: 0}
    y0, c1, d1 = [f.subs(std) for f in [y, c, d]]
    eta = -(d1.subs({37: 1, 38: 0}) + X * C / 2 - 2 * J * D) / 2
    assert eta.derivative(10) == o / 2
    assert eta == sub(hh[13], {14: S7}) + (X * C + S * D) / 4
    assert c1 == -2 * C * p + 2 * D * q
    assert d1 - X * c1 / 4 == -2 * eta * p + 2 * J * D + 3 * D * p * q / 2
    assert y0 == 4 * eta + C * p + 3 * D * q - 2 * r0 * F
    print("Finite-ell quadratic and its transverse derivative checked.")

    def red(f):
        return not sub(sub(f, {14: S7}), {18: 3 * S * X / 4 - p * q / 4})

    Dp = v[16] / 2 - 3 * v[19] * S / 8 + 3 * S * X**2 / 64
    Dq = v[17] / 2 - 3 * v[19] * X / 8 - 3 * S**2 / 16 + 7 * X**3 / 64
    B = 2 * p * Dp - 2 * q * Dq - 5 * J * p * X / 8 - S * p**3 / 32 - q**3 / 8
    assert red(r1 - 4 * J * g)
    assert red(c - c1 - g * B)
    assert red(d - (p + X) * c / 4 - (C * p**2 - 4 * eta * p - 4 * J * D) / 2)
    assert red(b + c / 2 - r1 * g + 10 * J * g**2 - 3 * J * k + C * p + D * q)
    assert red(y - c / 2 + 5 * J * k - 2 * J * g**2 - 4 * eta - 2 * C * p - 2 * D * q)
    print("Finite K equation checked.")


def gate_guards():
    import a_shift_high as sh

    e, k, u, w, _ell = sh.ctx.gens()[:5]
    p, q, T, B = sh.p, sh.q, sh.T, sh.B
    tau = sh.R[15]
    # Original E0 multiplied by k/ell^2, with ell=k/e.
    scaled = sh.zero
    for powers, c in sh.ee[0].to_dict().items():
        a, b, d, l, g = map(int, powers[:5])
        assert not g and b + d + l <= 2
        m = (2 - b - d - l, a + b + d + l - 1, b, d, 0, *powers[5:])
        scaled += sh.ctx.from_dict({m: c})
    n = k * (T * k / 4 + sh.M) - 2 * sh.A
    assert scaled == k * (2 * u * w - T + e * B) + e * tau - e**2 * n
    lam = k * T - e * (k * B + tau) / 2
    m = lam - k * (q * u + p * w)
    r0 = T - p * q / 2
    hp = k**2 * (2 * u * w * T) + 2 * m * (lam - m) + 3 * m**2
    hl = k**2 * (2 * u * w * T) + m * lam
    assert hl == hp - m * (m + lam)
    assert m + lam == k * (r0 + 2 * (u - p / 2) * (w - q / 2)) - e**2 * n - scaled
    guard = k * T * n - (k * B + tau) ** 2 / 4
    assert hp == (m + lam) ** 2 + e**2 * guard + k * T * scaled
    assert guard.derivative(30) == -k * T
    print("Finite K gate numerators and R11 slope checked.")


if __name__ == "__main__":
    linear_axis()
    quadratic_axis()
    small_quadratic()
    finite()
    gate_guards()
