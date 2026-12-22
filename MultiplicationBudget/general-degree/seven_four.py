"""Four odd coefficient directions in the real degree 44 problem."""

import json
from fractions import Fraction as Q
from itertools import pairwise
from math import comb
from pathlib import Path

from flint import arb, ctx
from flint import arb_mat as Mat

from adjoint_bounds import C as C0
from adjoint_check import ball, graph_test, jac
from seven_cone import SLOTS, WEIGHTS, equations

N = Q(1, 8)
D = Q(1, 4)
C = Q(191, 100)
B = C / C0
GRID = 1024


def limit(j):
    i = j // 2
    if j % 2 == 0:
        return D ** (22 - i) * (
            sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 21))
            + Q((21 - i) * comb(22, i), 22 ** (22 - i))
        )
    if i >= 17:
        return C ** (20 - i)
    d = D / 22
    return (
        N * D ** (20 - i) * sum(Q(comb(k, i), 22 ** (k - i)) for k in range(i, 17))
        + comb(17, i) * C**3 * d ** (17 - i)
        + (17 - i) * comb(18, i) * C**2 * d ** (18 - i)
        + comb(19, i) * comb(18 - i, 2) * B * d ** (19 - i)
        + comb(20, i) * comb(19 - i, 3) * d ** (20 - i)
    )


def projected(x, e, sg, rat=Q):
    t = x[5]
    m, u = e[:2]
    a, b = ((1, u), (-1, u), (u, 1))[sg]
    target = [e[2], e[3], a * t * t, e[4], b * t * t * t] + e[5:]
    return equations(x[:5] + [m * t] + x[6:], target, False, rat)


def partition(sg, block):
    left = -GRID if sg == 2 else 0
    for a, b, l, r, _ in block:
        assert left <= a < b <= GRID and -GRID <= l < r <= GRID
    xs = sorted({w for row in block for w in row[:2]})
    assert xs[0] == left and xs[-1] == GRID
    for u, v in pairwise(xs):
        last = -GRID
        for low, high in sorted((l, r) for a, b, l, r, _ in block if a <= u and v <= b):
            assert low == last
            last = high
        assert last == GRID


def verify(sg, box, H):
    i, j, k, l, entry = box
    centers = [ball(Q(i + j, 2 * GRID) / C0), ball(Q(k + l, 2 * GRID))] + [arb(0)] * 36
    smax = Q(entry["max"], 10**12)
    assert smax > 0
    radii = [Q(j - i, 2 * GRID) / C0, Q(l - k, 2 * GRID)] + [
        r * (smax / C) ** w
        for m, (r, w) in enumerate(zip(H, WEIGHTS, strict=True))
        if m not in (2, 4)
    ]
    radii = list(map(ball, radii))
    assert len(radii) == 38 and all(t > 0 for t in radii)
    x = [arb(n) / 10**17 for n in entry["center"]]
    V = Mat(entry["basis"]) * (arb(1) / 10**13)
    r = [arb(n) / 10**17 for n in entry["radius"]]
    assert (
        len(x) == 37
        and V.nrows() == 37
        and V.ncols() == 36
        and len(r) == 36
        and all(t > 0 for t in r)
    )
    J, F = jac(x, centers, sg, evaluator=projected)
    R = (J * V).inv().mid()
    assert 0 not in R.det()
    L = -(V * R * F).mid()
    rows = [
        [V[i, j] * r[j] for j in range(36)] + [L[i, j] * radii[j] for j in range(38)]
        for i in range(37)
    ]
    rows += [
        [arb(0)] * 36 + [int(i == j) * radii[j] for j in range(38)] for i in range(38)
    ]
    diff = sum(abs(t) for t in rows[5])
    assert abs(x[5]) - diff > 0 and abs(x[5]) + diff < ball(smax)
    kappa, g, ratios, _ = graph_test(sg, x, centers, rows, r, R, evaluator=projected)
    return max(t.upper() for t in ratios), kappa.lower(), g.lower(), int(x[5] > 0)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 200
    assert D**3 == N**2 and C0 == Q(1123, 100)
    assert SLOTS[2] == 37 and SLOTS[4] == 35
    H = [limit(j) for j in SLOTS] + [Q(1), D / 22]
    assert all(0 < h <= C**w for h, w in zip(H, WEIGHTS, strict=True))
    d = D / 22
    y37 = C**2 + 19 * d * B + 190 * d * d
    y35 = C**3 + 18 * d * C**2 + 171 * d * d * B + 1140 * d**3
    assert y37**3 < 2**7 and y35 < 8
    print("central bounds", y37, y35, flush=True)
    path = Path(__file__).with_name("seven-four-seeds.jsonl")
    data = [json.loads(line) for line in path.read_text(encoding="ascii").splitlines()]
    assert {row[0] for row in data} == {0, 1, 2}
    for edge in range(3):
        block = [row[1:] for row in data if row[0] == edge]
        partition(edge, block)
        out = []
        for row in block:
            try:
                out.append(verify(edge, row, H))
            except Exception:
                print("failed", edge, row[:4], flush=True)
                raise
        ratios, kappa, guards, pos = zip(*out, strict=True)
        print(
            "edge",
            edge,
            "boxes",
            len(out),
            "t positive",
            sum(pos),
            "ratio",
            max(ratios).str(9),
            "min kappa",
            min(kappa).str(8),
            "min guard",
            min(guards).str(8),
            flush=True,
        )
    print("all", len(data), "closed boxes passed")


if __name__ == "__main__":
    main()
