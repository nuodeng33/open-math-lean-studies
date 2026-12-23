"""Physical line certificates at the seven real translated quartics."""

import argparse
import os
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Rat
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import arb_mat, fmpq, fmpq_poly, fmpz_mat

import pure_center as native
from pure_check import check_chart
from quartic_power_check import Form, Poly, W, slot

BASE = Path(__file__).resolve().parent
DEN = 2**160
GRID = 2**24
SEED = 2**49


def records(n):
    shape = [
        tuple(map(int, l.split()))
        for l in (BASE / f"shifted-seven{n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    assert len(shape) == 7 and all(len(t) == 4 for t in shape)
    raw = (BASE / f"shifted-lines{n}.txt").read_text(encoding="ascii")
    by = {}
    for line in raw.splitlines():
        row = list(map(int, line.split()))
        f, s, z, lo, h, d, *x = row
        assert 0 <= f < 7 and z in (-1, 0, 1) and 0 < h <= 2 * GRID
        assert -GRID <= lo < lo + h <= GRID
        assert 1 <= s <= 64 and 1 <= d <= 64 and len(x) == n - 7 and x[5] == 0
        assert max(map(abs, x)) < 2**73
        by.setdefault((f, z), []).append(row)
    assert len(by) == 21
    out = []
    for f, (_, *center) in enumerate(shape):
        # A single fixed preliminary rescaling per line, across all three pieces.
        assert len({r[1] for z in (-1, 0, 1) for r in by[f, z]}) == 1
        counts = []
        for z in (-1, 0, 1):
            lo = 0 if z else -GRID
            for row in sorted(by[f, z], key=lambda r: r[3]):
                assert row[3] == lo
                lo += row[4]
                out.append((row, center))
            assert lo == GRID
            counts.append(len(by[f, z]))
        print("shape", f, "intervals (-, middle, +)", counts, flush=True)
    return out


def native_args(n, key, shape):
    _, s, z, i, h, d = key
    # Direct binomial expansion with a uniform worst-case shape error.
    a = Rat(2 * i + h, 2 * GRID)
    b = Rat(h, 2 * GRID)
    if z:
        mid, slope = a, b
    else:
        mid, slope = Rat(1), Rat(0)
    scale = Rat(s * d, 256)
    args = []
    for k, cd in enumerate(shape, 2):
        y = [
            -cd * Rat(comb(k, j), DEN) * scale**k * mid ** (k - j) * slope**j
            for j in range(k + 1)
        ]
        vals = [int(v * native.W // 1) for v in y]
        loss = sum(native.W * v != v0 for v, v0 in zip(y, vals, strict=True))
        extra = (abs(mid) + slope) ** k * scale**k * native.W / (2 * DEN)
        args.extend(vals + [0] * (8 - k) + [loss + int(-(-extra // 1))])
    mult = native.W * Rat(d, 16) ** (n - 3)
    rhs = [mult * z, Rat(0)] if z else [mult * a, mult * b]
    args.extend(
        [int(v // 1) for v in rhs] + [0] * 7 + [sum(v.denominator != 1 for v in rhs)]
    )
    assert len(args) == 40 and max(map(abs, args)) < 2**126
    return args


def fixed(data):
    row, center = data
    x = row[6:]
    n = len(x) + 7
    N = n - 8
    args = native.pack(native_args(n, row[:6], center))
    xx = native.pack(v * (native.W // SEED) for v in x)
    out = native.pack([0] * (N * N))
    assert native.lib.proposal_jac(xx, args, out) == 1
    mat = fmpz_mat(N, N, native.unpack(out, N * N))
    inv = (arb_mat(mat).inv() * native.W**2).mid()
    B = native.pack(v.floor().unique_fmpz() for v in inv.entries())
    code = native.lib.certify(xx, args, B, out)
    ratio, *m = native.unpack(out, 4)
    assert code > 0 and 0 <= ratio < 10**9 and min(m) > 0, (row[:6], code, ratio, m)
    return code, ratio, min(m) * 10**9 // native.W


def arbitrary(data):
    row, center = data
    _, s, z, i, h, d, *x = row
    n = len(x) + 7
    pos = fmpq_poly([2 * i + h, h]) / (2 * GRID)
    scale = fmpq(s, 16) * fmpq(d, 16)
    q = scale * (pos if z else fmpq_poly([1]))
    rhs = (fmpq_poly([z]) if z else pos) * fmpq(d, 16) ** (n - 3)

    def enclosure(p, radius=0):
        assert p.degree() <= 8
        poly = Poly()
        err = (W * radius).ceil() if radius else 0
        for j in range(p.degree() + 1):
            val = W * p[j]
            poly[slot(j, 0)] = val.floor()
            err += int(val != val.floor())
        return Form(poly, err)

    # The sum of the absolute coefficients of any power bounds its
    # value throughout the interval. Charge the algebraic uncertainty.
    abc = []
    t = q
    for coord in center:
        t = t * q
        abc.append(
            enclosure(-coord * t / DEN, sum(abs(r) for r in t.coeffs()) / (2 * DEN))
        )
    X = [Form(v * (W // SEED)) for v in x]
    X[5] = enclosure(rhs)
    return check_chart(X, abc)


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=[32, 44])
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--only", choices=["fixed", "arbitrary"])
    args = ap.parse_args()
    data = records(args.degree)
    print("intervals", len(data), flush=True)

    def show(label, vals):
        print(
            label,
            "steps",
            sorted(Counter(v[0] for v in vals).items()),
            "maximum ratio per billion",
            max(v[1] for v in vals),
            "minimum margin per billion",
            min(v[2] for v in vals),
            flush=True,
        )

    if args.only != "arbitrary":
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / ("test.dll" if os.name == "nt" else "test.so")
            native.build(args.degree, path, power_line=True)
            with ProcessPoolExecutor(
                args.jobs, initializer=native.start, initargs=(path,)
            ) as pool:
                show("fixed with traps", list(pool.map(fixed, data, chunksize=3)))
    if args.only != "fixed":
        with ProcessPoolExecutor(args.jobs) as pool:
            show("arbitrary precision", list(pool.map(arbitrary, data, chunksize=2)))
    print("PASS")


if __name__ == "__main__":
    run()
