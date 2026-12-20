"""Check the two compact sections in SEVEN-EXTERIOR.md and the extra weight bounds."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from importlib import import_module
from itertools import product
from pathlib import Path

from flint import arb, ctx
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring

import verify_arc as arc
from fourteen import equations

# verify_arc loads this local module from ../SIX-EXTERIOR-15.
cover = import_module("cover")

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
GRID = 65536
HALF = arb("0.5")
assert GRID == arc.GRID == cover.GRID


def angular(z, par, mode, half=HALF):
    G, J, U, V, Y, L, t = z
    A, C = par
    p2 = G + Y * V - L * U - 2 * Y
    p1 = J + G - L * V - 2 * U
    p0 = p2 + Y * J - L * G - 2 * Y * V - U * U * half
    r = -2 * J + 2 * V + 2 * U - 4 * L
    p0 -= t**3 * Y**2 * r * A * half
    o = 2 * L * p0 + 4 * Y * p1 + 2 * U * p2 + 2 * Y * V * J + G * G
    o6 = 2 * U * p0 + 2 * Y * V * p1 + 2 * G * p2 + Y * J * J
    o5 = 2 * V * p0 + 2 * G * p1 + 2 * J * p2
    o3 = 2 * J * p0 + 2 * p1 * p2
    f0 = 2 * (-p1 - p2 + L * J + 2 * G + U * V)
    f1 = -2 * p0 - 2 * Y * p1 + 2 * L * p2 + 4 * Y * J + 2 * U * G + Y * V * V
    f1 += t**5 * Y**3 * r * C
    f2 = 2 * (-p0 + L * p1 + 2 * p2 + U * J + V * G)
    f3 = 2 * (2 * p0 + U * p1 + V * p2 + G * J)
    s = U - Y - 1 + 2 * L
    v = V + 1 + 2 * L
    h = J + Y + 2 - 6 * L
    E = o6 + 2 * o
    W = h + 3 * s + 3 * v
    an = W - 4 * v
    bn = W - 4 * s
    return [
        f0,
        f1,
        f2,
        f3,
        2 * v * E - o * W,
        s * (o5 + 2 * o) - v * E,
        (
            s * (o3 - 6 * o) - h * E
            if mode == "s"
            else v * (o3 - 6 * o) - h * (o5 + 2 * o)
        ),
    ], [
        Y,
        s,
        v,
        r,
        W,
        16 * s * v + 8 * s * an + 8 * v * bn + 6 * an * bn,
        16 * s * v + 2 * an * bn,
        t * r,
    ]


def physical(z, par, mode, half=HALF):
    d, f, J, U, V, G, K = z
    s, A, B = par
    H = -d * V - f * U - 2 * d * f * J
    h2 = -d * G - f * V - J * U - 2 * d * d * f * f + K * d * half
    h1 = -d * H - f * G - J * V - 2 * d * f * U + K * f * half
    h0 = (
        -d * h2
        - f * H
        - J * G
        - 2 * d * f * V
        - U * U * half
        + K * (3 * d * d + 2 * J) * half * half
    )
    m7 = 2 * d * f
    t = [h0, h1, h2, H, G, V, U, m7, J, f, d, 0, 1]

    def sq(p, j):
        n = len(p)
        return sum(
            2 * p[i] * p[j - i]
            for i in range(max(0, j - n + 1), (j + 1) // 2)
            if i != n - 2 and j - i != n - 2
        ) + (p[j // 2] * p[j // 2] if j % 2 == 0 else 0)

    m = [
        2 * G + 2 * d * U + 2 * f * m7 + J * J,
        2 * V + 2 * d * m7 + 2 * f * J,
        2 * U + 2 * d * J + f * f,
        6 * d * f,
        2 * J + d * d,
        2 * f,
        2 * d,
        0,
        1,
    ]
    rho = K * K * half * half * half - s
    q4 = K * half * half

    def row(i):
        return sq(t, i) - q4 * sq(m, i) + (m[i] * rho if i < 9 else 0)

    p = U - f * f + d * d * d - 2 * d * J
    v = V - d * d * f - 2 * f * J
    h = H - f * f * f + 2 * d * d * d * f - 6 * d * f * J
    k = h - 3 * f * p - 3 * d * v
    o = K * row(8) + A
    x = K * row(6) + B - 2 * d * o
    y = K * row(5) - 2 * f * o
    w = K * row(3) - 6 * d * f * o
    return [row(i) for i in (11, 10, 9, 7)] + [
        2 * v * x - k * o,
        p * y - v * x,
        p * w - h * x if mode == "s" else v * w - h * y,
    ], [K, p, v, K, K, K, K, K]


# The first check adapts identity.py to the new pair of actual coefficients.
def angular_identity(sign, mode):
    q = Q(1, 2)
    R = Ring.get(["G", "J", "U", "V", "b", "L", "t", "A", "B", "C"])
    G, J, U, V, b, L, t, A, _B, C = R.gens()
    ell = sign * t
    scale = ell * b
    coords = [G, J, U, V, b**2, L, t]
    par = [A, C]
    T = {
        12: R.constant(1),
        10: R.constant(-1),
        9: -b,
        8: L,
        7: 2 * b,
        6: U,
        5: b * V,
        4: G,
        3: b * J,
    }

    def square(i):
        return sum(x * T.get(i - k, 0) for k, x in T.items())

    # Exact inverse kappa times the common coefficient rescaling.
    r = -square(15) // b
    Z = {15: sign, 12: A, 10: C}

    def row(i):
        numerator = r * scale ** (24 - i) * Z.get(i, 0)
        denominator = t**9 * b**8
        shifted = numerator // denominator
        assert shifted * denominator == numerator
        return square(i) + shifted

    assert not row(15)
    for i in [14, 13, 12]:
        T[i - 12] = -q * row(i)
        assert not row(i)
    # Rebuild the inverse from the mean X^16 at this scale.
    d, f = T[10], T[9]
    a, w = -d, -f
    mu = -a * d
    g = -a * f - w * d
    assert g == T[7]
    H6 = -w * f - d * mu
    H5 = -a * g - f * mu
    H3 = -g * mu - a * H5 - w * H6
    D, E, F = -2 * a, -2 * w, 6 * a * w
    p = T[6] - H6 - T[8] * D
    v = T[5] - H5 - T[8] * E
    h = T[3] - H3 - T[8] * F
    k = h + 3 * w * p + 3 * a * v
    o = row(8)
    U6, U5, U3 = [row(i) - o * coef for i, coef in zip([6, 5, 3], [D, E, F])]
    full = [row(i) for i in [11, 10, 9, 7]]
    full.extend(
        [
            2 * v * U6 - o * k,
            p * U5 - v * U6,
            p * U3 - h * U6 if mode == "s" else v * U3 - h * U5,
        ]
    )
    got, guards = angular(coords, par, mode, half=q)
    factors = [b, 1, b, b, b, b, b if mode == "s" else b * b]
    assert full == [x * y for x, y in zip(factors, got)]
    assert [b * b, p, v, r, k, t * r] == [
        guards[0],
        guards[1],
        b * guards[2],
        guards[3],
        b * guards[4],
        guards[7],
    ]
    m = 2 * p * v
    A0, B0, C0 = m * D + k * p, m * E + k * v, m * F + k * h

    def pivot(i, j):
        return m * C0 - A0 * j - B0 * i + 2 * i * j

    assert pivot(m * d - A0, m * f - B0) == b**2 * p * v * guards[5]
    assert pivot(m * a, m * w) == b**2 * p * v * guards[6]
    if sign == 1:
        # Test the exact AD formulas without differentiating Y=b^2.
        z = list(R.gens())[:7]
        zd = [cover.Dual(a, [int(i == k) for k in range(7)]) for i, a in enumerate(z)]
        rows, _ = angular(zd, par, mode, half=q)
        for row0 in rows:
            assert row0.v == [row0.x.derivative(i) for i in range(7)]


def physical_identity(mode):
    ring = Ring.get(["d", "f", "J", "U", "V", "G", "K", "s", "A", "B"])
    d, f, J, U, V, G, K, s, A, B = ring.gens()
    zz = ring.constant(0)
    T = {12: ring.constant(1), 10: d, 9: f, 8: J, 7: 2 * d * f, 6: U, 5: V, 4: G}

    def sq(tab, i):
        return sum((a * tab.get(i - k, zz) for k, a in tab.items()), zz)

    m = {i: sq(T, i + 16) for i in range(9)}

    def row(i):
        return sq(T, i) - K * sq(m, i) / 4 + (K * K / 8 - s) * m.get(i, zz)

    for i in (15, 14, 13, 12):
        T[i - 12] = -row(i) / 2
        assert not row(i)
    assert m == {i: sq(T, i + 16) for i in range(9)}
    a, b = -d, -f
    mu = -a * d
    H6 = -b * f - d * mu
    H5 = -a * T[7] - f * mu
    H3 = -T[7] * mu - a * H5 - b * H6
    p, v, h = [T[i] - thr - J * m[i] for i, thr in zip([6, 5, 3], [H6, H5, H3])]
    k = h + 3 * b * p + 3 * a * v
    o = K * row(8) + A
    x, y, w = [K * row(i) - o * m[i] for i in (6, 5, 3)]
    x += B
    full = [row(i) for i in (11, 10, 9, 7)]
    full.extend(
        [
            2 * v * x - k * o,
            p * y - v * x,
            p * w - h * x if mode == "s" else v * w - h * y,
        ]
    )
    vars0 = list(ring.gens())[:7]
    got, guards = physical(vars0, [s, A, B], mode, half=Q(1, 2))
    assert full == got and guards[1:3] == [p, v] and guards[-1] == K
    zd = [cover.Dual(a, [int(i == j) for j in range(7)]) for i, a in enumerate(vars0)]
    rows, _ = physical(zd, [s, A, B], mode, half=Q(1, 2))
    assert all(row0.v == [row0.x.derivative(i) for i in range(7)] for row0 in rows)


def quadratic_weights():
    rows, _ = equations()
    # Orders in rho of physical K,U,W,L,G,b,a and the target slots.
    wt = (
        [-4, -2, 3, -2, -4, 3, 0]
        + [16 - i for i in range(15)]
        + [36 - i for i in range(3, 16)]
    )
    expected = [
        (None, None),
        (32, 30),
        (None, 28),
        (30, 28),
        (None, 28),
        (None, 30),
        (None, 30),
    ]
    for j, row in enumerate(rows[:7]):
        terms = row.monoms()
        assert all(
            sum(m[k] for k in (7, 22, 24, 25, 27, 29, 31)) == 1
            for m in terms
            if m[29] or m[31]
        )
        extra = [-1, 6, 1, 1, 5, 5, 5][j]
        for idx, k in enumerate((29, 31)):
            lowest = min(
                (sum(int(d) * w for d, w in zip(m, wt)) + extra for m in terms if m[k]),
                default=None,
            )
            assert lowest == expected[j][idx]
            assert all(
                (sum(int(d) * w for d, w in zip(m, wt)) + extra) % 2 == 0
                for m in terms
                if m[k]
            )
    # Twice the exponents in the simultaneous-growth assertion.
    growth = {
        7: 32,
        8: 24,
        9: 22,
        10: 14,
        11: 22,
        12: 14,
        13: 8,
        22: 57,
        24: 54,
        25: 52,
        26: 42,
        27: 48,
        28: 40,
        29: 35,
        30: 26,
        31: 21,
        32: 12,
        33: 6,
    }
    extra_terms = (8, 9, 10, 11, 12, 13, 26, 28, 29, 30, 31, 32, 33)
    margins = []
    for i, row in enumerate(rows[:7]):
        extra = [-1, 6, 1, 1, 5, 5, 5][i]
        orders = []
        for m in row.monoms():
            if any(m[k] for k in extra_terms):
                order = sum(int(n) * v for n, v in zip(m, wt)) + extra
                assert order % 2 == 0
                orders.append(
                    27 * order - 17 * sum(int(m[k]) * v for k, v in growth.items())
                )
        margins.append(min(orders))
    assert margins == [32, 112, 24, 24, 58, 24, 24]
    print("Quadratic R5, margins for simultaneous growth", margins)
    for degree, weights in [
        (18, [18, 17, 15, 17, 15, 14, 12, 14, 12, 11, 11, 10, 8, 6, 8, 6, 5]),
        (12, [12, 11, 9, 11, 9, 8, 6, 8, 6, 5, 8, 7, 5, 3, 5, 3, 2]),
    ]:
        for slot, power in zip([*range(24, 34), *range(7, 14)], weights, strict=True):
            assert 57 * power > degree * growth[slot]
    print("Both R3 strict exponent comparisons checked")


def identities():
    for mode in ("s", "v"):
        for sign in (1, -1):
            angular_identity(sign, mode)
        physical_identity(mode)
    quadratic_weights()
    print("Both charts, both signs and the derivative identities checked")


def axis_check():
    table = {}
    for line in (HERE / "seven_angles.txt").read_text("ascii").splitlines():
        a, b, i, h, mode, *seed = line.split()
        a, b, i, h = map(int, (a, b, i, h))
        assert abs(a) == abs(b) == 1 and mode in ("s", "v")
        assert h > 0 and 0 <= i - h < i + h <= GRID
        assert len(seed) == 7 and all(arb(v).is_finite() for v in seed)
        table.setdefault((a, b), []).append((i, h, mode, seed))
    orig = arc.eqs
    try:
        arc.eqs = angular
        for a, b in product([-1, 1], repeat=2):
            end = 0
            reports = []
            for i, h, mode, seed in sorted(table[a, b]):
                assert i - h == end
                reports.append(arc.test(a, b, i, h, mode, seed))
                end = i + h
            assert end == GRID
            print("Arc", a, b, len(reports), *(float(max(v)) for v in zip(*reports)))
    finally:
        arc.eqs = orig


def load_boxes():
    for line in (HERE / "seven_physical.txt").read_text("ascii").splitlines():
        data = line.split()
        assert len(data) == 17
        signs = tuple(map(int, data[:3]))
        center = tuple(map(int, data[3:7]))
        mode = data[7]
        n, m = map(int, data[8:10])
        assert signs in set(product((-1, 1), repeat=3)) and mode in ("s", "v")
        assert 2 <= m <= n <= 14 and all(arb(q).is_finite() for q in data[10:])
        yield signs, center, mode, n, m, data[10:]


def run_box(record):
    signs, center, mode, n, m, seed = record
    orig, oldchart = cover.eqs, cover.chart
    try:
        cover.eqs, cover.chart = physical, mode
        ctx.prec = 156
        report = cover.test(mode, signs, [arb(x) / GRID for x in center], seed, n, m)
        assert all(x.is_finite() for x in report) and cover.accepts(report), (
            record,
            report,
        )
        return tuple(map(float, report))
    finally:
        cover.eqs, cover.chart = orig, oldchart


def physical_check(jobs):
    records = list(load_boxes())
    for sig in product((-1, 1), repeat=3):
        boxes = [r[1] for r in records if r[0] == sig]
        cover.covers(boxes)
        print("Domain", sig, len(boxes), flush=True)
    if jobs > 1:
        with ProcessPoolExecutor(jobs) as pool:
            reports = list(pool.map(run_box, records))
    else:
        reports = list(map(run_box, records))
    q, r, g = zip(*reports)
    print(
        "All",
        len(records),
        "boxes. Worst contraction, radius, guard:",
        max(q),
        max(r),
        min(g),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=1)
    jobs = parser.parse_args().jobs
    assert jobs > 0
    identities()
    axis_check()
    physical_check(jobs)
