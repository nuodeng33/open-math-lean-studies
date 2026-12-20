"""Exact monomial and pivot checks for H-CONFINEMENT.md."""

import sympy as sp
from h_finite import (
    G,
    U,
    V,
    W,
    c,
    delta,
    eps,
    g1,
    g2,
    lift,
    o,
    oldM,
    p,
    q,
    rho,
    sub,
    system,
    targets,
    v,
    x,
    y,
    zz,
)
from h_half import initial

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def raw():
    forms, C, m0 = system()
    m = m0 + v[16] * (y**2 / 8 + x**3 / 32)
    m_p = m0 - v[17] * y * x**2 / 32
    for slope, goal in [(16, m), (17, m_p)]:
        a16 = 3 * v[19] * y / 4 - 3 * y * x**2 / 32 + (2 * v[16] if slope == 16 else 0)
        a17 = (
            3 * v[19] * x / 4
            + 3 * y**2 / 8
            - 7 * x**3 / 32
            + (2 * v[17] if slope == 17 else 0)
        )
        arg = {
            5: y / 4,
            6: x / 4,
            18: 3 * x * y / 4,
            16: a16,
            17: a17,
            14: a17 * y / 2
            - 3 * v[19] * x * y / 8
            - y**3 / 8
            + y * x**3 / 32
            + x * a16 / 2,
        }
        assert goal == sub(lift(oldM), arg)
    assert m.derivative(10) == o

    # m and c are independent on the actual target.
    def convert(f):
        return sub(sub(f, {10: 2 * v[10] - m}), {13: 5 * c - 4 * C})

    assert v[10] == convert(m)
    assert c == convert(C)
    return [convert(f) for f in forms]


def bounded(rows):
    rows = [sub(f, {2: W + eps * (q * g2 - v[16])}) for f in rows]
    rows[3] -= eps * g1 * rows[0]
    rows[4] -= eps * q * (5 * v[19] / 8 - 13 * x**2 / 32) * rows[1]
    rows[5] += eps * q * g1 * rows[1]
    rows[6] -= (
        eps
        * q
        * (v[16] + (5 * v[19] / 8 - 15 * x**2 / 32) * q + y * x**2 / 64)
        * rows[1]
    )

    # Weights in the two bounded-q charts. Columns 22..34 carry independent
    # factors e^3 R_i/k after the indicated powers have been removed.
    lam = {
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
    db = {
        0: 5,
        1: 5,
        2: 6,
        4: 6,
        10: 1,
        13: 1,
        14: 6,
        17: 2,
        35: 6,
        37: 5,
        40: 5,
        **{j: 9 for j in range(22, 35)},
    }
    dm = {
        0: 2,
        1: 4,
        2: 1,
        10: 1,
        14: 3,
        17: 2,
        37: 4,
        38: 1,
        40: 5,
        **{j: 6 for j in range(22, 35)},
    }
    dR = {
        0: 3,
        1: 5,
        2: 1,
        13: -1,
        14: 3,
        17: 2,
        37: 5,
        38: 1,
        40: 6,
        **{j: 9 for j in range(22, 35)},
    }
    orders = [1, 1, 1, 2, 2, 2, 2, 1]
    powers = [5, 5, 6, 11, 11, 11, 11, 5]
    powerR = [6, 5, 1, 6, 6, 6, 7, 6]
    pwm = [5, 4, 1, 5, 5, 5, 6, 5]

    def wt(t, w):
        return sum(int(t[i]) * j for i, j in w.items())

    leads = []
    for i, f in enumerate(rows):
        group = {}
        for b, z in f.terms():
            n = wt(b, lam) - orders[i]
            r = wt(b, dR) - powerR[i]
            a = wt(b, dm) - pwm[i]
            g = wt(b, db) - powers[i]
            assert min(n, r, a, g) >= 0
            # Dq/q^2 in the first chart, Dq/m^2 in the second.
            assert g == 6 * n + a - r + 2 * b[17]
            if n == 0 and not b[17]:
                assert not (a or g or r) and not any(b[22:35])
                entry = list(b)
                for j in (10, 38, 40):
                    entry[j] = 0
                entry = tuple(entry)
                group[entry] = group.get(entry, 0) + z
        leads.append(V.from_dict(group))
    a = leads
    cut = {37: -4 * o, 1: -2 - eps / 16}
    assert a[0] == eps / 16 + U - 3 * p / 4 - 1
    assert a[1] == -eps / 8 - 2 * U + p
    assert sub(a[5], cut) == -eps * (G + delta - 32 * eps * c) / 8
    assert sub(a[2], cut) == -2 * W + G + delta / 4
    assert sub(a[7], cut) == -2 - eps / 32
    cut[4] = 32 * eps * c - delta
    cut[2] = delta / 8 + cut[4] / 2
    for i, h in zip([3, 4, 6], targets(o, c)):
        assert sub(a[i], cut) == h
    print("Both bounded-q charts, including q/m zero or infinite, checked.")


def wide(rows):
    # Before replacing R by (J/m)R, every R factor has at least one extra J.
    for i, f in enumerate(rows):
        n0 = [1, 1, 1, 2, 2, 2, 2, 1][i]
        for b, _ in f.terms():
            e = sum(b[j] for j in (0, 1, 2, 4, 14, 35, 37, 40)) + sum(b[22:35]) - n0
            assert e >= 0
    print("All residual monomials absorb their 1/m denominator.")

    # On the J=R'=Dq=0 face, with all xi retained, (9) is exact.
    exponent = {0: 3, 1: 1, 2: 2, 4: 3, 13: 1, 14: 3, 35: 6, 37: 1, 38: -1}
    m = v[10]
    gw = m * rho**3 * (32 * eps * c - delta)
    ww = eps * (g2 - rho * v[16]) + gw / 2 + m * rho**3 * delta / 8
    cut = {
        37: -4 * o,
        1: -2 - eps / 16,
        4: gw,
        2: ww,
        13: m * c,
        14: m * v[14],
        35: m * delta,
    }
    desired = [zz] * 7 + [-2 - eps / 32]
    for i, h in zip([3, 4, 6], targets(o, c)):
        desired[i] = m * rho**3 * h
    for i, f in enumerate(rows):
        out = zz
        for b, k in f.terms():
            if b[17] or any(b[22:35]):
                continue
            n = (
                sum(b[j] for j in (0, 1, 2, 4, 14, 35, 37, 40))
                - [1, 1, 1, 2, 2, 2, 2, 1][i]
            )
            if n:
                continue
            h = (
                sum(int(b[j]) * e for j, e in exponent.items())
                - [0, 1, 2, 3, 3, 3, 2, 0][i]
            )
            assert h >= 0
            out += V.from_dict({(*b[:38], 0, h, 0): k})
        assert sub(out, cut) == desired[i]
    print("Exact overlap on the full reciprocal-coordinate face.")


if __name__ == "__main__":
    # h_finite has already loaded the pinned upstream modules.
    import a_index_zero as old

    m = initial(old, False)
    for flag in (False, True):
        mat = initial(old, flag, True)
        assert not any(sp.expand(z) for z in mat - m)
    print("Moving residues and both axes, including y approaching zero, checked.")
    rows = raw()
    bounded(rows)
    wide(rows)
