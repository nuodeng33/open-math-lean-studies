"""A three-axis certificate at degrees 32 and 44 in ordinary coordinates, with no moving table."""

import argparse
import itertools
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from quartic_power_check import (
    ORDER,
    SIXS,
    SLOTS,
    Form,
    Matrix,
    Poly,
    Radius,
    W,
    arb_mat,
    ceil,
    criterion,
    ctx,
    flatten,
    model,
    slot,
    square,
)

GRID = 2**16
SEED = 2**47


def system(X, derivative=False):
    return model(X, (0, 0, 0), derivative, zeta=1)


def check(row):
    if not __debug__:
        raise RuntimeError("enable assertions")
    main, x0, y0, width, *seed = row
    N = len(seed) - 1
    assert N in (24, 36)
    active = [i for i in range(N + 1) if i != 5]
    slots = SIXS if N == 24 else SLOTS
    assert len(seed) == N + 1 and seed[5] == 0
    target = [Form(0) for i in slots]
    target[slots.index(abs(main))] = Form(W if main > 0 else -W)
    axis = iter([j for j in (3, 5, 6) if j != abs(main)])
    for j, lo in enumerate((x0, y0)):
        p = Poly([(2 * lo + width) * (W // (2 * GRID))])
        p[slot(1 - j, j)] = width * (W // (2 * GRID))
        target[slots.index(next(axis))] = Form(p)
    ctx.prec = 190
    X = [Form(a * (W // SEED)) for a in seed]
    Form.degree = 0
    Form.certify = False
    for it in range(2):
        y, j = system(X, True)
        mat = square(N, [v.p[0] for v in flatten(j)])
        inv = (arb_mat(mat).inv() * (W * W)).mid()
        B = square(N, [v.floor().unique_fmpz() for v in inv.entries()])
        if it == 0:
            step = B * Matrix(
                N, 1, [a.p[0] - b.p[0] for a, b in zip(y, target, strict=True)]
            )
            for i, d in zip(active, step.entries(), strict=True):
                X[i].p[0] -= d // W
    for it in range(1, ORDER + 1):
        Form.degree = it
        y = system(X)
        ids = [slot(it - a, a) for a in range(it + 1)]
        step = B * Matrix(
            [[v.p[j] - w.p[j] for j in ids] for v, w in zip(y, target, strict=True)]
        )
        for k, i in enumerate(active):
            for t, j in enumerate(ids):
                X[i].p[j] = -step[k, t] // W
    Form.certify = True
    Y, J = system(X, True)
    L, R, E = criterion([a - b for a, b in zip(Y, target, strict=True)], J, B)
    total = [a.total() for a in X]
    r = [0] * N
    for it in range(24):
        if max(r) > W:
            return -1
        if any(2 * abs(X[i].p[0]) <= total[i] + r[i] for i in (0, 4)):
            return -2
        if N == 36 and 2 * X[21].p[0] <= total[21] + r[20]:
            return -3
        err = Matrix(N, 1)
        if it:
            zz = [Radius(a) for a in total]
            for i, d in zip(active, r, strict=True):
                zz[i].b = d
            err = Matrix(N, 1, [v.c for v in system(zz)])
        lhs = (E + R * err) * W + L * Matrix(N, 1, r)
        b = [ceil(v, W**4) for v in lhs.entries()]
        if it and all(u < v for u, v in zip(b, r, strict=True)):
            margins = [2 * abs(X[i].p[0]) - total[i] - r[i] for i in (0, 4)]
            if N == 36:
                margins.append(2 * X[21].p[0] - total[21] - r[20])
            return (
                it,
                max(int(ceil(10**9 * u, v)) for u, v in zip(b, r, strict=True)),
                int(min(margins) * 10**9 // W),
            )
        r = [max(v, ceil(57 * u, 50) + W // 10**19) for u, v in zip(b, r, strict=True)]
    return -4


def verify(row):
    out = check(row)
    if type(out) is int:
        raise ValueError(row[:4], out)
    return out


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, choices=(32, 44))
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    rows = [
        list(map(int, line.split()))
        for line in Path(__file__)
        .with_name(f"ordinary356-{args.n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    assert all(len(r) == args.n - 3 for r in rows)
    faces = (3, 5, 6, -6)
    assert {r[0] for r in rows} == set(faces)
    for fixed in faces:
        low = 0 if abs(fixed) == 6 else -GRID
        cells = [r[1:4] for r in rows if r[0] == fixed]
        assert all(
            w > 0 and low <= i <= GRID - w and -GRID <= j <= GRID - w
            for i, j, w in cells
        )
        cuts = sorted({u for i, _, w in cells for u in (i, i + w)} | {low, GRID})
        for lo, hi in itertools.pairwise(cuts):
            pos = -GRID
            for y, w in sorted((j, w) for i, j, w in cells if i <= lo and hi <= i + w):
                assert pos == y
                pos = y + w
            assert pos == GRID
    print("cover checked", len(rows), "closed cells", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = []
        for idx, val in enumerate(pool.map(verify, rows)):
            results.append(val)
            if idx % 100 == 99:
                print(idx + 1, "checked", flush=True)
    for a in faces:
        q = [v for v, r in zip(results, rows, strict=True) if r[0] == a]
        print(
            "fixed",
            a,
            "cells",
            len(q),
            "maximum steps",
            max(i for i, _, _ in q),
            "max ratio x 1e9 <=",
            max(y for _, y, _ in q),
            "minimum guard x 1e9 >=",
            min(z for _, _, z in q),
        )
    print("PASS")


if __name__ == "__main__":
    main()
