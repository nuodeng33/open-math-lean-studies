"""Cover the boundary of the third shifted odd scale at degree 32."""

import json
from fractions import Fraction as Q
from itertools import pairwise
from math import comb
from pathlib import Path

from flint import arb, ctx

from b_cone import slots, system, weights
from b_tangent import verify

N = 12
D = Q(21, 4)
C = 48
B = Q(C, 8)
GRID = 2**24


def equation(t, k):
    s, u, m = t[11:14]
    a, b = ((1, u), (-1, u), (u, 1), (u, -1))[k]
    z = t[14:]
    data = z[:2] + [a * s * s, z[2], b * s * s * s] + z[3:]
    return system(t[:11] + [s * m], data, rat=lambda x, y: arb(x) / y)


def upper(j):
    i = j // 2
    if j % 2 == 0:
        return D ** (16 - i) * (
            sum(Q(comb(lv, i), 16 ** (lv - i)) for lv in range(i, 15))
            + Q((15 - i) * comb(16, i), 16 ** (16 - i))
        )
    if i >= 11:
        return Q(C ** (14 - i))
    d = D / 16
    return (
        N * D ** (14 - i) * sum(Q(comb(lv, i), 16 ** (lv - i)) for lv in range(i, 11))
        + comb(11, i) * d ** (11 - i) * C**3
        + (11 - i) * comb(12, i) * d ** (12 - i) * C**2
        + comb(13, i) * comb(12 - i, 2) * d ** (13 - i) * B
        + comb(14, i) * comb(13 - i, 3) * d ** (14 - i)
    )


def cover(boxes):
    for r, dr, m, dm, _ in boxes:
        assert all(type(x) is int for x in (r, dr, m, dm))
        assert -GRID <= r - dr < r + dr <= GRID
        assert 0 <= m - dm < m + dm <= GRID // 8
    cuts = sorted({r + s * dr for r, dr, *_ in boxes for s in (-1, 1)})
    assert cuts[0] == -GRID and cuts[-1] == GRID
    for left, right in pairwise(cuts):
        seg = sorted(
            (m - dm, m + dm)
            for r, dr, m, dm, _ in boxes
            if r - dr <= left and right <= r + dr
        )
        end = 0
        for lo, hi in seg:
            assert lo == end
            end = hi
        assert end == GRID // 8


def ball(x):
    return arb(x.numerator) / x.denominator


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 200
    assert slots[2] == 25 and slots[4] == 23 and N**2 < D**3 < 50**2
    H = [upper(j) for j in slots] + [Q(1), D / 16]
    assert all(0 < v <= C**w for v, w in zip(H, weights, strict=True))
    d = D / 16
    cap23 = C**3 + 12 * d * C**2 + 78 * d**2 * B + 364 * d**3
    assert cap23 < 50**3
    print("normalized raw coefficient 23 bound", cap23, flush=True)
    records = json.loads(
        Path(__file__).with_name("b-four-seeds.json").read_text(encoding="ascii")
    )
    assert {k for k, *_ in records} == set(range(4))
    for k in range(4):
        boxes = [row[1:] for row in records if row[0] == k]
        cover(boxes)
        ratios = []
        signs = []
        for index, (r, dr, m, dm, rec) in enumerate(boxes):
            h = Q(rec["H"], 10**12)
            assert h > 0
            p = [arb(r) / GRID, arb(m) / GRID] + [arb(0)] * 24
            eps = [arb(dr) / GRID, arb(dm) / GRID] + [
                ball(H[i] * (h / C) ** weights[i]) for i in range(26) if i not in (2, 4)
            ]
            t, ratio = verify(rec, k, p, eps, equation=equation)
            assert 0 not in t and abs(t) < ball(h) and ratio < 1, (
                k,
                index,
                r,
                m,
                t,
                h,
                ratio,
            )
            signs.append(int(t > 0))
            ratios.append(ratio)
        print(
            "edge",
            k,
            "boxes",
            len(boxes),
            "positive scales",
            sum(signs),
            "max ratio",
            max(ratios).str(10),
            flush=True,
        )
    print("all", len(records), "closed boxes passed")


if __name__ == "__main__":
    run()
