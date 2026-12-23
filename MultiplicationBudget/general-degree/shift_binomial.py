"""Arbitrary-precision proof on the three compactified binomial curves."""

import argparse
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from nil_grades import GRID, field, refine, rows
from quartic_power_check import (
    ORDER,
    Form,
    Matrix,
    Poly,
    Radius,
    W,
    ceil,
    criterion,
    slot,
)


def shapes(n):
    assert n in (32, 44)
    s = 3 if n == 32 else 4
    d = n // 4 - 2
    c = Q(s * comb(n, 9), comb(n, 5))
    return c, {
        n - 5 - 4 * j: Q(s * comb(n, 5 + 4 * j), comb(n, 5)) / c**j for j in range(1, d)
    }


def target(n, mode, lo, width):
    # Change t to center+rad*u. All rational coefficients are enclosed.
    assert mode in (-1, 0, 1)
    center = Q(2 * lo + width, 2 * GRID)
    rad = Q(width, 2 * GRID)
    _, shape = shapes(n)
    data = {}
    for j, (r, f) in enumerate(shape.items(), start=1):
        data[r] = (
            [f]
            if not mode
            else [f * comb(j, i) * center ** (j - i) * rad**i for i in range(j + 1)]
        )
    data[3] = [Q(mode)] if mode else [2 * center - 1, 2 * rad]
    assert set(data) <= set(rows(n))
    Y = []
    for r in rows(n):
        p = Poly([])
        err = 0
        for i, a in enumerate(data.get(r, [])):
            assert i <= ORDER
            t, remainder = divmod(W * a.numerator, a.denominator)
            p[slot(i, 0)] = t
            err += int(remainder != 0)
        Y.append(Form(p, err))
    return Y


def check(n, mode, lo, width, data):
    t = target(n, mode, lo, width)
    X, B = refine(data, t)
    y, J = field(X, True)
    M, R, delta = criterion([s - v for s, v in zip(y, t, strict=True)], J, B)
    u = [v.total() for v in X]
    g, d = (10, 1) if n == 32 else (77, 9)
    G = X[0] * X[4] * g + d
    m = n - 8
    cur = [0] * m
    for it in range(35):
        if max(cur) > W:
            return -1
        guard = (2 * abs(G.p[0]) - G.total()) * W - g * (
            u[4] * cur[0] + u[0] * cur[4] + cur[0] * cur[4]
        )
        if guard <= 0:
            return -2
        if n == 44:
            guard = min(guard, (2 * X[21].p[0] - u[21] - cur[20]) * W)
            if guard <= 0:
                return -3
        err = Matrix(m, 1)
        if it:
            vals = [Radius(a) for a in u]
            for i, z in enumerate(cur):
                vals[i + (i >= 5)].b = z
            err = Matrix(m, 1, [v.c for v in field(vals)])
        w = (delta + R * err) * W + M * Matrix(m, 1, cur)
        bnd = [ceil(q, W**4) for q in w.entries()]
        if it and all(t < r for t, r in zip(bnd, cur, strict=True)):
            ratio = max(ceil(10**9 * t, r) for t, r in zip(bnd, cur, strict=True))
            return it, int(ratio), int(guard * 10**12 // W**2)
        cur = [
            max(t, ceil(57 * r, 50) + W // 10**21)
            for t, r in zip(bnd, cur, strict=True)
        ]
    return -4


def records(n):
    d = Path(__file__).with_name(f"shift-binomial{n}.txt")
    out = {i: [] for i in (-1, 0, 1)}
    for line in d.read_text(encoding="ascii").splitlines():
        mode, lo, width, *data = map(int, line.split())
        assert mode in out and len(data) == n - 7 and data[5] == 0
        assert width > 0 and max(map(abs, data)) < 2**70
        out[mode].append((lo, width, data))
    for cells in out.values():
        pos = 0
        cells.sort()
        for lo, w, _ in cells:
            assert lo == pos
            pos += w
        assert pos == GRID
    return out


def verify(n):
    assert GRID == 2**18 and W == 2**128 and ORDER == 8
    c, shape = shapes(n)
    print("degree", n, "c", c, "powers", len(shape), "integer enclosure checks")
    for mode, cells in records(n).items():
        results = []
        for lo, width, data in cells:
            r = check(n, mode, lo, width, data)
            assert type(r) is tuple and r[1] < 10**9 and r[2] > 0, (mode, lo, width, r)
            results.append(r)
        print(
            "mode",
            mode,
            "cells",
            len(cells),
            "max steps",
            max(r[0] for r in results),
            "ratio per billion",
            max(r[1] for r in results),
            "guard per trillion",
            min(r[2] for r in results),
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=(32, 44))
    verify(ap.parse_args().degree)
    print("PASS")
