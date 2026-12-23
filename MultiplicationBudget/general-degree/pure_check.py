"""Arbitrary-precision verification of regular pure quartic powers."""

import argparse
import itertools
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from quartic_power_check import (
    D0,
    FACES,
    ORDER,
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
    pairs,
    slot,
    square,
)

GRID = 2**16
SEED = 2**49


def partition(rows, n):
    assert {r[0] for r in rows} == set(range(5))
    assert all(
        len(r) == n - 2
        and r[10] == 0
        and (r[4] in (16, 32) if n == 32 else 8 <= r[4] <= 64)
        for r in rows
    )
    for face, (fixed, _) in enumerate(FACES):
        lo, hi = [0 if i == 1 else -GRID for i in range(3) if i != fixed]
        cells = [r[1:4] for r in rows if r[0] == face]
        assert all(
            w > 0 and lo <= i <= GRID - w and hi <= j <= GRID - w for i, j, w in cells
        )
        edges = sorted({t for a, _, w in cells for t in (a, a + w)} | {lo, GRID})
        for left, right in itertools.pairwise(edges):
            pos = hi
            for b, w in sorted(
                (b, w) for a, b, w in cells if a <= left and a + w >= right
            ):
                assert pos == b
                pos = b + w
            assert pos == GRID


def arguments(row):
    face, i, j, w, scale, *seed = row
    assert 8 <= scale <= 64
    fixed, sign = FACES[face]
    abc = []
    ext = iter([i, j])
    band = 0
    for axis in range(3):
        d = axis + 2
        factor, rem = divmod(W * scale**d, 16**d)
        assert rem == 0 and factor % (2 * GRID) == 0
        if axis == fixed:
            abc.append(Form(sign * factor))
        else:
            span = factor // (2 * GRID)
            val = Poly([span * (2 * next(ext) + w)])
            val[D0 + band] = w * span
            abc.append(Form(val))
            band += 1
    x = [Form((W // SEED) * v) for v in seed]
    return x, abc


def equation(x, abc, jac=False):
    return model(x, abc, jac, zeta=1)


def check(row):
    x, abc = arguments(row)
    return check_chart(x, abc)


def check_chart(x, abc):
    """The fixed entry x[5] may be an interval polynomial on the parameter box."""
    ctx.prec = 220
    var = [i for i in range(len(x)) if i != 5]
    n = len(var)
    assert n in (24, 36)
    Form.certify = False
    Form.degree = 0
    for it in range(2):
        y, j = equation(x, abc, True)
        mat = square(n, [v.p[0] for v in flatten(j)])
        inv = (arb_mat(mat).inv() * (W * W)).mid()
        B = square(n, [v.floor().unique_fmpz() for v in inv.entries()])
        if not it:
            step = B * Matrix(n, 1, [a.p[0] for a in y])
            for i, d in zip(var, step.entries(), strict=True):
                x[i].p[0] -= d // W
    for it in range(1, ORDER + 1):
        Form.degree = it
        y = equation(x, abc)
        ids = [slot(*p) for p in pairs(it)]
        step = B * Matrix([[v.p[l] for l in ids] for v in y])
        for k, i in enumerate(var):
            for t, h in enumerate(ids):
                x[i].p[h] = -step[k, t] // W
    Form.certify = True
    y, j = equation(x, abc, True)
    L, R, E = criterion(y, j, B)
    total = [a.total() for a in x]
    domain = [Radius(a.total()) for a in abc]
    r = [0] * n
    for it in range(60):
        if max(r) > W:
            raise ValueError("radius")
        margins = [2 * abs(x[i].p[0]) - total[i] - r[i] for i in (0, 4)]
        if n == 36:
            margins.append(2 * x[21].p[0] - total[21] - r[20])
        if min(margins) <= 0:
            raise ValueError("guard")
        err = Matrix(n, 1)
        if it:
            zz = [Radius(a) for a in total]
            for i, v in zip(var, r, strict=True):
                zz[i].b = v
            err = Matrix(n, 1, [v.c for v in equation(zz, domain)])
        lhs = (E + R * err) * W + L * Matrix(n, 1, r)
        b = [ceil(v, W**4) for v in lhs.entries()]
        if it and all(u < v for u, v in zip(b, r, strict=True)):
            return (
                it,
                max(int(ceil(10**9 * u, v)) for u, v in zip(b, r, strict=True)),
                int(min(margins) * 10**9 // W),
            )
        r = [max(v, ceil(57 * u, 50) + W // 10**22) for u, v in zip(b, r, strict=True)]
    raise ValueError("no inclusion")


def work(row):
    if not __debug__:
        raise RuntimeError("enable assertions")
    try:
        return check(row)
    except (AssertionError, ArithmeticError, ValueError) as exc:
        return repr(exc)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, choices=(32,))
    ap.add_argument("--data", type=Path)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    root = args.data or Path(__file__).resolve().parent
    rows = [
        list(map(int, line.split()))
        for line in (root / f"pure-center{args.n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    partition(rows, args.n)
    print("cover checked", len(rows), "cells", flush=True)
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = []
        for idx, val in enumerate(pool.map(work, rows)):
            results.append(val)
            if type(val) is str:
                print("FAIL", idx + 1, rows[idx][:5], val, flush=True)
            if idx % 100 == 99:
                print(idx + 1, "checked", flush=True)
    for side in range(5):
        data = [
            v
            for v, r in zip(results, rows, strict=True)
            if r[0] == side and type(v) is tuple
        ]
        print(
            "face",
            side,
            "cells",
            len(data),
            "max steps",
            max(i for i, _, _ in data),
            "max ratio x 1e9 <=",
            max(r for _, r, _ in data),
            "minimum guard x 1e9 >=",
            min(g for _, _, g in data),
            flush=True,
        )
    assert all(type(v) is tuple for v in results)
    print("PASS")


if __name__ == "__main__":
    main()
