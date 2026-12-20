"""ROOT-PLANE.md. Exact seven-row identities, original guards, and closed intervals."""

from itertools import product
from pathlib import Path

from flint import arb
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as Ring

import verify_arc as arc

if not __debug__:
    raise RuntimeError("Use assertions.")

HALF = arc.HALF


def eqs(z, par, mode, half=HALF):
    d, f, J, U, V, G, K = z
    s, T = par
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
        + T * half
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
        return (
            sq(t, i)
            - q4 * sq(m, i)
            + (m[i] * rho if i < 9 else 0)
            - (T * m[i - 4] if i >= 4 else 0)
        )

    p = U - f * f + d * d * d - 2 * d * J
    v = V - d * d * f - 2 * f * J
    h = H - f * f * f + 2 * d * d * d * f - 6 * d * f * J
    k = h - 3 * f * p - 3 * d * v
    o = K * row(8)
    x = K * row(6) - 2 * d * o
    y = K * row(5) - 2 * f * o
    w = K * row(3) - 6 * d * f * o
    cc = 12 * d * f * p * v + k * h
    # First guard H(d-A6,f-A5), second H(-d,-f)
    a1 = 2 * d * v - (4 * d * v + k)
    b1 = 2 * f * p - (4 * f * p + k)
    g1 = 2 * cc - (4 * d * v + k) * b1 - (4 * f * p + k) * a1 + 2 * a1 * b1
    g2 = cc + (4 * d * v + k) * f * p + (4 * f * p + k) * d * v + 4 * d * f * p * v
    return [row(i) for i in (11, 10, 9, 7)] + [
        2 * v * x - k * o,
        p * y - v * x,
        p * w - h * x if mode == "s" else v * w - h * y,
    ], [p, v, k, f, g1, g2, K]


def identity(mode):
    ring = Ring.get(["d", "f", "J", "U", "V", "G", "K", "s", "T"])
    d, f, J, U, V, G, K, s, T = ring.gens()
    zero = ring.constant(0)
    P = {12: ring.constant(1), 10: d, 9: f, 8: J, 7: 2 * d * f, 6: U, 5: V, 4: G}

    def sq(tab, i):
        return sum((a * tab.get(i - k, zero) for k, a in tab.items()), zero)

    m = {i: sq(P, i + 16) for i in range(9)}

    def row(i):
        return (
            sq(P, i)
            - K * sq(m, i) / 4
            + (K * K / 8 - s) * m.get(i, zero)
            - T * m.get(i - 4, zero)
        )

    for i in (15, 14, 13, 12):
        P[i - 12] = -row(i) / 2
        assert not row(i)
    assert m == {i: sq(P, i + 16) for i in range(9)}
    a, b = -d, -f
    mu = -a * d
    H6 = -b * f - d * mu
    H5 = -a * P[7] - f * mu
    H3 = -P[7] * mu - a * H5 - b * H6
    p, v, h = [P[i] - thr - J * m[i] for i, thr in zip([6, 5, 3], [H6, H5, H3])]
    k = h + 3 * b * p + 3 * a * v
    o = K * row(8)
    x, y, w = [K * row(i) - o * m[i] for i in (6, 5, 3)]
    full = [row(i) for i in (11, 10, 9, 7)]
    full.extend(
        [
            2 * v * x - k * o,
            p * y - v * x,
            p * w - h * x if mode == "s" else v * w - h * y,
        ]
    )
    vars0 = list(ring.gens())[:7]
    got, guards = eqs(vars0, [s, T], mode, half=Q(1, 2))
    assert full == got
    den = 2 * p * v
    d6, d5, d3 = [den * m[i] + k * j for i, j in zip([6, 5, 3], [p, v, h])]

    def pivot(i, j):
        return den * d3 - d6 * j - d5 * i + 2 * i * j

    gp, gl = guards[4:6]
    assert guards == [p, v, k, f, gp, gl, K]
    assert pivot(den * d - d6, den * f - d5) == p * v * gp
    assert pivot(den * a, den * b) == 2 * p * v * gl
    zd = [arc.Dual(a, [int(i == j) for j in range(7)]) for i, a in enumerate(vars0)]
    rows, _ = eqs(zd, [s, T], mode, half=Q(1, 2))
    assert all(row0.v == [row0.x.derivative(i) for i in range(7)] for row0 in rows)


def check():
    for mode in ("s", "v"):
        identity(mode)
    table = {}
    path = Path(__file__).with_name("root_plane.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        a, b, i, h, mode, *seed = line.split()
        a, b, i, h = map(int, (a, b, i, h))
        assert abs(a) == abs(b) == 1 and mode in ("s", "v")
        assert h > 0 and 0 <= i - h < i + h <= arc.GRID
        assert len(seed) == 7 and all(arb(v).is_finite() for v in seed)
        table.setdefault((a, b), []).append((i, h, mode, seed))
    orig = arc.eqs
    try:
        arc.eqs = eqs
        for a, b in product((-1, 1), repeat=2):
            end = 0
            reports = []
            for i, h, mode, seed in sorted(table[a, b]):
                assert i - h == end
                q, r = arc.test(a, b, i, h, mode, seed)
                assert q < arb("0.416") and r < arb("0.000004")
                reports.append((q, r))
                end = i + h
            assert end == arc.GRID
            print(
                "Signs",
                a,
                b,
                "segments",
                len(reports),
                "max q and radius",
                *(float(max(v)) for v in zip(*reports)),
            )
    finally:
        arc.eqs = orig


if __name__ == "__main__":
    check()
