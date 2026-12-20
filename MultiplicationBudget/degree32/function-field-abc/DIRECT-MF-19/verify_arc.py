"""Full univariate Arb-polynomial validation of the R14,R13 competition."""

import sys
from itertools import product
from pathlib import Path

from flint import arb, arb_mat, ctx
from flint import arb_poly as Poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "SIX-EXTERIOR-15"))
from cover import Absolute, Dual, asum

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
ctx.prec = 180
GRID = 65536
HALF = arb("0.5")


def eqs(z, par, mode, half=HALF):
    G, J, U, V, Y, L, t = z
    A, C = par
    p2 = G + Y * V - L * U - 2 * Y - t * Y * (-2 * J + 2 * V + 2 * U - 4 * L) * A * half
    p1 = J + G - L * V - 2 * U
    p1 = p1 - t**2 * Y * (-2 * J + 2 * V + 2 * U - 4 * L) * C * half * half * half
    p0 = p2 + Y * J - L * G - 2 * Y * V - U * U * half
    o = 2 * L * p0 + 4 * Y * p1 + 2 * U * p2 + 2 * Y * V * J + G * G
    o6 = 2 * U * p0 + 2 * Y * V * p1 + 2 * G * p2 + Y * J * J
    o5 = 2 * V * p0 + 2 * G * p1 + 2 * J * p2
    o3 = 2 * J * p0 + 2 * p1 * p2
    f0 = 2 * (-p1 - p2 + L * J + 2 * G + U * V)
    f1 = -2 * p0 - 2 * Y * p1 + 2 * L * p2 + 4 * Y * J + 2 * U * G + Y * V * V
    f2 = 2 * (-p0 + L * p1 + 2 * p2 + U * J + V * G)
    f3 = 2 * (2 * p0 + U * p1 + V * p2 + G * J)
    s = U - Y - 1 + 2 * L
    v = V + 1 + 2 * L
    h = J + Y + 2 - 6 * L
    r = -2 * J + 2 * V + 2 * U - 4 * L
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


def evaluate(z, par, mode):
    u = [Dual(x, [int(j == k) for j in range(7)]) for k, x in enumerate(z)]
    f, guards = eqs(u, par, mode)
    return [x.x for x in f], [x.v for x in f], [x.x for x in guards]


def test(a, b, cn, hw, mode, seed):
    u = arb(cn) / GRID
    par = [a * (1 - u), b * u]
    z = list(map(arb, seed))
    for _ in range(5):
        f, J, _ = evaluate(z, par, mode)
        B = arb_mat(J).inv().mid()
        dx = (B * arb_mat([[t] for t in f])).entries()
        z = [(x - y).mid() for x, y in zip(z, dx, strict=True)]
    z = [Poly([x]) for x in z]
    t = Poly([u, arb(hw) / GRID])
    par = [a * (1 - t), b * t]
    for i in range(1, 10):
        f, _ = eqs(z, par, mode)
        dx = (B * arb_mat([[x[i]] for x in f])).entries()
        for row, delta in zip(z, dx, strict=True):
            row[i] = (-delta).mid()
    f, J, guards = evaluate(z, par, mode)
    mats = [arb_mat([[x[i] for x in row] for row in J]) for i in range(7)]
    inv = [mats[0].inv().mid()]
    for k in range(1, 7):
        conv = sum((inv[k - j] * mats[j] for j in range(1, k + 1)), arb_mat(7, 7))
        inv.append((-conv * inv[0]).mid())
    B = [[Poly([mat[i, j] for mat in inv]) for j in range(7)] for i in range(7)]

    def dot(row, col):
        return sum((x * y for x, y in zip(row, col, strict=True)), Poly())

    # No series truncation in any acceptance test below.
    err = max(asum(dot(row, f)).upper() for row in B)
    rad = 3 * err + arb("1e-38")
    assert 0 < rad < arb("0.005")
    major, guard_major = eqs(
        [Absolute(Poly([asum(x) + rad, 1])) for x in z],
        [Absolute(asum(t)) for t in par],
        mode,
    )
    hess = [2 * x.p[2] for x in major]
    norms = []
    for i, row in enumerate(B):
        main = sum(asum(dot(row, col) - int(i == j)) for j, col in enumerate(zip(*J)))
        lips = main + rad * sum(asum(x) * s for x, s in zip(row, hess, strict=True))
        assert lips < arb("0.6")
        norms.append(lips.upper())
    assert guards[-1][0] > 0
    for j, (p, v) in enumerate(zip(guards, guard_major, strict=True)):
        assert 2 * abs(p[0]) - asum(p) - rad * v.p[1] > 0, (a, b, cn, hw, j)
    return max(norms), rad.upper()


if __name__ == "__main__":
    table = {}
    for line in (HERE / "arc-final.txt").read_text(encoding="ascii").splitlines():
        sa, sb, i, h, mode, *seed = line.split()
        a, b, i, h = map(int, (sa, sb, i, h))
        assert abs(a) == abs(b) == 1 and mode in ("s", "v") and len(seed) == 7
        assert (
            h > 0
            and 0 <= i - h < i + h <= GRID
            and all(arb(x).is_finite() for x in seed)
        )
        table.setdefault((a, b), []).append((i, h, mode, seed))
    for a, b in product([-1, 1], repeat=2):
        end = 0
        reports = []
        for i, h, mode, seed in sorted(table[a, b]):
            assert i - h == end
            reports.append(test(a, b, i, h, mode, seed))
            end = i + h
        assert end == GRID
        print(
            (a, b),
            len(reports),
            "cells; all guards pass; max q and radius",
            *(float(max(v)) for v in zip(*reports)),
        )
