"""A joint common completion over every 44-degree high block.

Exact integer intervals. All imported project code uses the standard
library. No discovery run is required.
"""

import json
from pathlib import Path

import eight_cubic
from dyadic_chart import J1, UNIT, Box, Jet, Poly, linear, refine, verify
from joint_cubic import invertible
from joint_fibers import boxes, make_six, power, quo, read, seven, six, values

if not __debug__:
    raise RuntimeError("enable assertions")

data = json.loads(Path(__file__).with_name("common_fiber.json").read_text())
PIVOTS = [5, 7, 9]
LOW = [3, 5, 6, 7, 8, 9, 10, 11]
ROWS = [[0, 7, 5, 2, 4], [0, 1, 2, 4, 3], [0, 2, 4, 1, 8]]


def graph(starts, t):
    rows = []
    for i in range(3):
        a = six(starts[42 * i : 42 * i + 42], i)[0]
        rows.extend((a - t).c[:43])
    return rows


def certify():
    raw = [a * (UNIT >> 46) for a in data["direct"]]
    co = dict(zip(data["rows"], raw[126:], strict=True))
    base = power(44) + power(3)
    for r, c in co.items():
        if r not in PIVOTS:
            base = base + power(r) * Jet(Box(c), {})

    def move(w):
        return base + linear(w, [power(r) for r in PIVOTS])

    def joint(z):
        return Poly(graph(z, move(z[126:])) + [J1])

    u = refine(joint, raw[:126] + [co[r] for r in PIVOTS], 4)
    verify(joint, u, 115, 25, 127, 4)
    box = boxes(u, 115)
    z = values(box)
    Y = move(z[126:])

    def terminal(v):
        return Poly((seven(v)[0] - Y).c[:43] + [J1])

    v = refine(terminal, [a * (UNIT >> 46) for a in data["seven"]], 5)
    verify(terminal, v, 73, 25, 80, 4)
    assert v[23] - (UNIT >> 73) > UNIT // 2
    print("regular dominant seven-product completion")
    ds = []
    for i in range(3):
        a = z[42 * i : 42 * i + 42]
        _, Z, D, V = six(a, i)
        h = a[5] - a[2] * a[1] - a[3] * a[0] + (a[0] * a[1] + a[0] * a[1])
        assert abs(h.v.c) - h.v.r > UNIT // 32
        assert all(abs(D[10].v.c - v.c) > D[10].v.r + v.r + (UNIT >> 15) for v in ds)
        ds.append(D[10].v)
        # All three divisors belong to the corresponding first four spaces.
        # The quotient correction is also in that space.
        fix = read(quo(Y, D) - Z, V)
        zz = a[:25] + [c + t for c, t in zip(a[25:31], fix, strict=True)]
        invertible(make_six(i), [b.v for b in zz])
        print("divisor", "ABC"[i], "rows", ROWS[i])

        def full(w, i=i):
            target = linear(w[126:], [power(r) for r in LOW])
            d = six(w[42 * i : 42 * i + 42], i)[2]
            return Poly(graph(w, target) + [d[r] for r in ROWS[i]] + [J1])

        model = type("Full", (), {"chart": staticmethod(full)})
        invertible(model, box[:126] + [Box(0)] * 8)
    print("PASS common high block, rank five in each of three real divisors")


def first_stage():
    seed = [v * UNIT // 10**17 for v in eight_cubic.SEED]
    m = refine(eight_cubic.chart, seed, 5)
    verify(eight_cubic.chart, m, 174, 15, 184, 3)

    def swapped(z):
        y = eight_cubic.chart(z)
        T, V, _, _ = eight_cubic.polar_pair(z)
        D = T + linear(z[42:46], V[::-1]) + power(0) * z[53]
        v = y.c[:]
        for i, j in zip([8, 7, 6, 10, 11], [0, 2, 1, 4, 5], strict=True):
            v[i] = D[j]
        return Poly(v)

    model = type("Divisor", (), {"chart": staticmethod(swapped)})
    invertible(model, boxes(m, 174))
    print("PASS first divisor rank five at the 56-degree center")


if __name__ == "__main__":
    certify()
    first_stage()
