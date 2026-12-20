"""H-finite: one pair of compatible scales and exact jets."""

import sympy as sp
from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

upstream()
from a_shift_high import B as oldB
from a_shift_high import M as oldM
from a_uniform_axis import E, G, J, U, V, W, delta, eps, o, p, q, rho, sub, v, zz

x, y = v[21], v[20]
A, c = v[14], v[13]
g0 = v[19] / 2 - x**2 / 8
g1 = v[19] / 2 - 3 * x**2 / 8
g2 = -v[19] / 8 + 3 * x**2 / 64


def lift(f):
    return V.from_dict({(*m, 0, 0, 0, 0, 0, 0): z for m, z in f.to_dict().items()})


def system():
    # In the new slots (S7,S9,S10) read (A,Dp,Dq).
    a, b = (x - p) / 4, (y - q) / 4
    arg = {3: o, 5: b, 6: a, 18: 3 * x * y / 4 + J}
    arg[16] = 2 * v[16] + 3 * v[19] * y / 4 - 3 * y * x**2 / 32
    arg[17] = 2 * v[17] + 3 * v[19] * x / 4 + 3 * y**2 / 8 - 7 * x**3 / 32
    arg[14] = (
        -A
        + J * g1
        + arg[17] * y / 2
        - 3 * v[19] * x * y / 8
        - y**3 / 8
        + y * x**3 / 32
        + x * arg[16] / 2
    )
    hh = [o]
    for i in range(1, 11):
        raw = zz if i == 1 else arg.get(23 - i, v[23 - i])
        hh.append((raw - sum((hh[j] * hh[i - j] for j in range(1, i)), zz)) / 2)
    assert -2 * hh[9] == A
    C = hh[10] / 2
    assert C.derivative(13) == o / 4 and not C.derivative(14)
    m = sub(lift(oldM), arg).subs({i: 0 for i in (14, 16, 17, 37, 38, 40)})
    T = J + 3 * p * q / 4
    lam = T - eps * sub(lift(oldB), arg) / 2 - v[34] / 2
    rows = [sub(f, arg) for f in E]
    rows[6] = rows[7] + 2 * q * rows[4] + (q + b) * rows[5]
    rows[4] += G * (rows[3] + p * rows[2] - q * rows[1]) / 2
    rows[3] -= (q * rows[1] + p * rows[2]) / 2
    rows[4] -= eps * W * y * rows[2]
    rows[5] += eps * W * y * rows[2]
    rows[6] -= eps * W * (5 * q * y / 4 - y**2 / 8 - x**3 / 32) * rows[2]
    return [sub(f, {2: q / 2 + W, 4: G - eps * g0}) for f in rows[:7] + [lam]], C, m


def expansion(rows, wide):
    # rho denotes q in the finite chart, 1/q in the wide chart.
    j0 = {
        0: 1,
        1: 1,
        2: 1,
        4: 1,
        14: 1,
        35: 1,
        37: 1,
        40: 1,
        **{j: 2 for j in range(22, 35)},
    }
    j1 = {
        0: 3,
        1: 1,
        2: 2,
        4: 3,
        13: 1,
        14: 3,
        35: 6,
        37: 1,
        38: -1,
        **{j: 3 for j in range(22, 35)},
    }
    j2 = {
        0: 3,
        1: 5,
        2: 1,
        14: 3,
        17: 2,
        37: 5,
        38: 1,
        40: 6,
        **{j: 9 for j in range(22, 35)},
    }
    orders = [1, 1, 1, 2, 2, 2, 2, 1]
    powers = [0, 1, 2, 3, 3, 3, 2, 0] if wide else [6, 5, 1, 6, 6, 6, 7, 6]
    jets = []
    for i, f in enumerate(rows):
        groups = {}
        for m, z in f.terms():
            n = sum(int(m[j]) * k for j, k in j0.items()) - orders[i]
            h = sum(int(m[j]) * k for j, k in (j1 if wide else j2).items()) - powers[i]
            assert min(n, h) >= 0, (i, n, h)
            if wide and h > 3 or not wide and (n or m[16] or m[17]):
                continue
            key = list(m)
            key[38] = 0
            key[40] = n
            key[39] = h
            key = tuple(key)
            groups[key] = groups.get(key, 0) + z
        jets.append(V.from_dict(groups))
    return jets


def targets(m, z):
    return [
        eps * A + 2 * eps**2 * (m + z) - eps * delta / 64 - 2 * delta,
        -2 * eps**2 * z + 9 * eps * delta / 64 + 3 * delta,
        -(eps**2) * (m + 3 * z) + eps * delta / 4 + 6 * delta,
    ]


def finite(rows, C, m):
    a = expansion(rows, False)
    z = rho * C.subs({16: 0, 17: 0, 40: 0})
    cut = {37: -4 * o, 1: -2 - eps / 16}
    assert a[0] == eps / 16 + U - 3 * p / 4 - 1
    assert a[1] == -eps / 8 - 2 * U + p
    assert not sub(a[0], cut) and not sub(a[1], cut)
    assert sub(a[2], cut) == 2 * eps * rho**3 * g2 - 2 * W + G + delta / 4
    assert sub(a[5], cut) == -eps * (G + delta - 32 * eps * z) / 8
    cut[4] = 32 * eps * z - delta
    cut[2] = eps * rho**3 * g2 + delta / 8 + cut[4] / 2
    assert not sub(a[2], cut)
    assert sub(a[7], cut) == -2 - eps / 32
    for i, h in zip([3, 4, 6], targets(m, z)):
        assert sub(a[i], cut) == h, (i, sub(a[i], cut) - h)
    print("Finite chart and shrinking strong axis checked.")


def wide(rows, C, m):
    rows = [sub(f, {13: 5 * c - 4 * C}) for f in rows]
    m = sub(m, {13: 5 * c - 4 * C}).subs({13: 0, 16: 0, 17: 0, 40: 0})
    a = expansion(rows, True)
    sol = {37: -4 * o, 1: -2 - eps / 16, 4: zz, 2: eps * g2}

    def coef(i, n):
        pol = sub(a[i], sol)
        return V.from_dict(
            {(*key[:39], 0, key[40]): z for key, z in pol.terms() if key[39] == n}
        )

    assert a[0].subs({39: 0}) == eps / 16 + U - 3 * p / 4 - 1
    assert a[1].subs({39: 0}) == -eps / 8 - 2 * U + p
    base = {37: -4 * o, 1: -2 - eps / 16}
    assert sub(a[5].subs({39: 0}), base) == -eps * G / 8
    assert sub(a[2].subs({39: 0}), base) == 2 * eps * g2 - 2 * W + G
    assert not any(coef(i, 0) for i in range(7))
    assert coef(7, 0) == -2 - eps / 32
    for n in [1, 2, 3]:
        f, h = coef(0, n), coef(1, n)
        sol[37] += rho**n * (4 * f + 2 * h)
        sol[1] += rho**n * (2 * f + 3 * h / 2)
        sol[4] += rho**n * ((8 * coef(5, n)) // eps)
        sol[2] += rho**n * coef(2, n) / 2
        assert not any(coef(i, n) for i in [0, 1, 2, 5])
        if n < 3:
            assert not any(coef(i, n) for i in [3, 4, 6])
    for i, h in zip([3, 4, 6], targets(m, c)):
        d0 = coef(i, 3).subs({40: 0, 16: 0, 17: 0})
        assert d0 == h, (i, d0 - h)
    print("Wide chart: exact cancellations through order 2 and the cubic coefficient.")


def scalar():
    t, e, k, m, z, A = sp.symbols("t e k m z A")
    E = e * A + 2 * e**2 * (m + z) - e * k / 64 - 2 * k
    F = -2 * e**2 * z + 9 * e * k / 64 + 3 * k
    H = -(e**2) * (m + 3 * z) + e * k / 4 + 6 * k
    assert sp.expand(H - 2 * F - e * (e * (z - m) - k / 32)) == 0
    Y = {z: m * t, e: -192 * (1 - t) / (9 - 5 * t)}
    Y[k] = 32 * Y[e] * (t - 1) * m
    assert not sp.cancel(F.subs(Y))
    assert not sp.cancel(E.subs(Y) - Y[e] * (A - Y[e] * m * (3 - 19 * t) / 6))
    f = 128 * (1 - t) * (3 - 19 * t) / (t**3 * (9 - 5 * t))
    p = sp.Poly(sp.fraction(sp.cancel(f.diff(t)))[0], t)
    assert p.count_roots(-sp.oo, 0) == 0
    assert p.count_roots(0, sp.Rational(1, 5)) == 0
    assert f.subs(t, sp.Rational(1, 5)) < f.subs(t, -3) < 0
    h = -Y[e] / 32
    L = h - 2
    M = 2 - h
    assert not sp.cancel(2 * (h - 1) * (-2) + M * L + h * h)
    assert not sp.cancel(
        2 * (h - 1) * (-2) + 2 * M * (2 * (h - 1) - 2) + 3 * M * M + h * h
    )
    assert f.diff(t).subs(t, -1) < 0 and f.diff(t).subs(t, sp.Rational(1, 10)) < 0
    print("All real directions, gate limits and the second root for x=-3 checked.")


if __name__ == "__main__":
    forms, C0, M0 = system()
    finite(forms, C0, M0)
    wide(forms, C0, M0)
    scalar()
