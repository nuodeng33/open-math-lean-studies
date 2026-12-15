"""Exact checks for AUDIT.md. Same dependencies and path as weights.py."""

from itertools import pairwise, product

import cover
from a_uniform_axis import V, o, sub, v, zz
from flint import fmpq as Q
from flint import fmpq_mat as Matrix
from weights import lin, quart

if not __debug__:
    raise RuntimeError("Run with assertions.")

# Jointly normalized remainders.  rho^3 = t.
labels = (3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
rates = dict(zip(labels, (12, 12, 11, 9, 11, 9, 8, 6, 8, 6, 5)))
assert tuple(V.names()[19 + i] for i in labels) == tuple("R" + str(i) for i in labels)
Z, W, d, P = v[0], v[2], v[35], v[37]
j = v[18] - 3 * v[20] * v[21] / 4
axes = (1, 2, 34, 4)


def graded_rows(linear):
    """Linear = L. In T, keep r independent but remove r from each R-ratio."""
    rows = lin.rows if linear else quart.Ee
    for i in (0, 1, 2, 3, 4, 5, 7):
        # In T, the fourth pivot Ee[3] is F5, Ee[4,5] are Ge[3,4].
        div = 0 if i == 2 or (not linear and i == 3) else 5
        groups = [{} for _ in range(4)]
        for index, coef in rows[i].to_dict().items():
            a = list(index)
            assert not any(a[h] for h in (5, 6, 23, 36, 38, 39))
            k = sum(a[22:34])
            weight = 5 * (a[0] + a[1] + a[37]) + sum(
                a[h] * (23 - h) for h in range(7, 22)
            )
            weight += sum(
                a[19 + h] * (32 - h - 3 * (rates[h] + 6 * linear)) for h in labels
            )
            weight -= sum(
                a[h] * 3 * (s + 3 * linear) for h, s in enumerate((7, 5, 3, 5, 3, 2), 8)
            )
            if linear:
                assert not a[35]
                weight += 17 * a[34] + 5 * a[40]
            else:
                assert not a[3] and not a[40] and a[34] >= k
                a[34] -= k
                a[0] += 3 * k
                a[36] = k  # independent symbol representing 1/d
                weight += 5 * a[34] + 9 * a[35] + 6 * k
            power, rem = divmod(weight - div, 3)
            assert not rem and power >= 0
            if not linear and i < 4 and (k or sum(a[8:14])):
                assert power >= 3
            if power < 4:
                m = tuple(a)
                assert m not in groups[power]
                groups[power][m] = coef
        yield [V.from_dict(entry) for entry in groups]


def solve_T():
    rows = list(graded_rows(False))
    init = [P / 2 - Z, -2 * o, j - P, zz]
    vals = dict(zip(axes, init))
    assert all(not sub(row[0], vals) for row in rows[:4])
    jac = [[sub(row[0].derivative(k), vals) for k in axes] for row in rows[:4]]
    assert jac == [
        [-4, P - 2 * Z, 1, 0],
        [-2, -4 * Z, 0, P - 2 * Z],
        [0, -2, 0, -4],
        [0, 0, 0, -16],
    ]
    # degree <=3 in t. Substitute constants first, then solve the triangular
    # coefficient system at each new order. Truncate only powers of t.
    t = v[39]

    def coeff(row, h):
        total = zz
        for k in range(h + 1):
            total += sub(row[k], vals) * t**k
        return V.from_dict(
            {
                a[:39] + (0,) + a[40:]: c
                for a, c in total.to_dict().items()
                if a[39] == h
            }
        )

    for h in range(1, 4):
        a, b, c, e = (coeff(row, h) for row in rows[:4])
        dg = e / 16
        dw = c / 2 - 2 * dg
        du = (b - 4 * Z * dw + (P - 2 * Z) * dg) / 2
        dr = -a + 4 * du - (P - 2 * Z) * dw
        for k, delta in zip(axes, (du, dw, dr, dg)):
            vals[k] += t**h * delta
        assert all(not coeff(row, h) for row in rows[:4])
    for row in rows[4:]:
        assert all(not coeff(row, h) for h in range(3))

    # Compare all three order-14 residual coefficients to the predicted
    # centers when all moving labels except R3 are zero.
    root = [o, zz]
    for n in range(2, 10):
        root.append((v[23 - n] - sum(root[k] * root[n - k] for k in range(1, n))) / 2)
    A = -2 * root[9]
    cut = {**{k: 0 for k in range(8, 14)}, **{19 + i: 0 for i in labels[1:]}}
    assert [coeff(row, 3).subs(cut) for row in rows[4:]] == [
        Z * A + d * (Z - P - j),
        d * (-9 * Z + 15 * P / 4 - 3 * j / 4),
        d * (-8 * Z + 4 * P - 4 * j) - 4 * Z**6 * v[22] * v[36],
    ]
    print("T: exact pivots, divisibility through order 14, and leading forms passed.")


def solve_L():
    cut = {**{k: 0 for k in range(8, 14)}, **{19 + i: 0 for i in labels[1:]}}
    rows = [row[0].subs(cut) for row in graded_rows(True)]
    for i, f in enumerate(rows):
        for m in f.monoms():
            assert m[0] + m[1] + m[37] + m[40] - 5 * m[22] == int(i != 2)
    assert all(not f.derivative(22) for f in rows[:6])
    assert rows[-1].derivative(22) == 2 * Z**6 * W
    ids = (0, 1, 2, 3, 4, 37)
    F = [f.subs({40: 1, 22: 0}) for f in rows]
    assert all(
        all(not a or k in ids for k, a in enumerate(m)) for f in F for m in f.monoms()
    )
    y = [
        Q(n, 10**12)
        for n in (
            -155782038027,
            939396649685,
            1914430464280,
            -249291552911,
            350635637774,
            -3341736959410,
        )
    ]

    def evaluate(f):
        point = [Q(0)] * len(v)
        for k, x in zip(ids, y):
            point[k] = x
        return f(*point)

    def newton():
        B = Matrix([[evaluate(f.derivative(i)) for i in ids] for f in F[:6]]).inv()
        return B, (B * Matrix([[evaluate(f)] for f in F[:6]])).entries()

    for _ in range(3):
        step = newton()[1]
        y = [Q(int((x - dx) * 10**50), 10**50) for x, dx in zip(y, step)]
    rad = Q(1, 10**22)

    def lip(f, k):
        return sum(
            abs(c) * a * (a - 1 if k == 2 else 1) * 4 ** (a - k)
            for m, c in f.to_dict().items()
            if (a := sum(m)) >= k
        )

    B, step = newton()
    assert max(map(abs, y)) + rad < 4 and min(map(abs, y)) > rad and y[2] > rad
    assert max(map(abs, step)) < rad / 4
    norm = max(sum(map(abs, row)) for row in B.tolist())
    assert rad * norm * max(lip(f, 2) for f in F[:6]) < Q(1, 4)
    assert evaluate(F[-1]) + rad * lip(F[-1], 1) < 0
    print("L: one exact rational contraction and the last-row sign passed.")


def overlaps():
    for m in (12, 18):
        add = 6 if m == 18 else 0
        assert m * 16 < 29 * (11 if m == 18 else 8)
        for i in labels[1:]:
            exponent = 27 if i == 5 else (15 - i) * Q(87, 32)
            assert i == 5 or exponent < 32 - i
            assert m * exponent <= 29 * (rates[i] + add)
        for i, rate in enumerate((7, 5, 3, 5, 3, 2), 1):
            assert m * min(16 - i, Q(29 * rate, 12)) <= 29 * (rate + add // 2)
    print("All joint overlaps with alpha=87/32 passed.")


def tiling():
    """Sweep vertical endpoints, checking that horizontal strips tile exactly."""
    for j in (7, 9, 11, 13):
        data = list(cover.read(j))
        for sig in product((-1, 1), repeat=3):
            boxes = [
                (x - h, x + h, y - k, y + k) for s, (x, y, h, k), *_ in data if s == sig
            ]
            assert all(
                0 <= lft < rgt <= cover.GRID and 0 <= b < t <= cover.GRID
                for lft, rgt, b, t in boxes
            )
            ticks = sorted({0, cover.GRID} | {h for row in boxes for h in row[2:]})
            for bot, top in pairwise(ticks):
                x = 0
                for a, b in sorted(
                    (a, b) for a, b, c, d in boxes if c <= bot and top <= d
                ):
                    assert x == a
                    x = b
                assert x == cover.GRID
        print(j, len(data), "boxes tile all eight squares.")


if __name__ == "__main__":
    tiling()
    solve_L()
    solve_T()
    overlaps()
