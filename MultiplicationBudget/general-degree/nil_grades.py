"""Density near the second high-coefficient hypersurface at degrees 32 and 44.

The characteristic-zero integer inequalities are those of QFACE-CERTIFICATE.
The targets lie in the algebra with U^4=0. Use assertions and Python >=3.10.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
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
    pairs,
    slot,
    square,
)

GRID = 2**18
SEED = 2**48


def groups(n):
    # Each key is 3*(k-i)/u-2 for the term Z^i U^u.
    weights = defaultdict(list)
    for j in rows(n):
        i, u = divmod(j, 4)
        if u:
            weights[Fraction(3 * (n // 4 - i), u) - 2].append(j)
    blocks = {tuple(v) for v in weights.values()}
    if n == 32:
        blocks.add((26, 23, 19))
    else:
        # The two earlier mixed edges handle weight one. At weights
        # four and seven we may swap the lower layers when needed.
        assert (
            weights[1] == [38, 35]
            and weights[4] == [37, 30, 23]
            and weights[7] == [33, 22, 11]
        )
        for b in (1, 4, 7):
            blocks.remove(tuple(weights[b]))
        blocks.update({(30, 23), (22, 11)})
    return blocks


def parameters(items, signed, lo, width):
    """Return twice-grid integers for constant and two linear coefficients."""
    main = abs(signed)
    assert main in items
    q = {main: ((2 * GRID if signed > 0 else -2 * GRID), 0, 0)}
    for i, (j, t) in enumerate(zip([a for a in items if a != main], lo, strict=True)):
        q[j] = (2 * t + width, (i == 0) * width, (i == 1) * width)
    return q


def records(n):
    p = Path(__file__).with_name(f"nil-grades{n}.txt")
    out = []
    for line in p.read_text(encoding="ascii").splitlines():
        r = list(map(int, line.split()))
        assert len(r) == n
        z = r[3]
        items = tuple(t for t in r[:3] if t)
        assert list(items) + [0] * (3 - len(items)) == r[:3]
        lo = tuple(r[4 : 3 + len(items)])
        assert all(t == 0 for t in r[3 + len(items) : 6])
        assert abs(z) in items and r[12] == 0
        out.append((items, z, lo, r[6], r[7:]))
    return out


def partition(data, n):
    """Check exact closed tilings by a tree of aligned dyadic cells."""
    blocks = groups(n)
    faces = defaultdict(list)
    for items, z, lo, w, _ in data:
        faces[items, z].append((lo, w))
    assert set(faces) == {(t, j * s) for t in blocks for j in t for s in (-1, 1)}
    for (items, _), cells in faces.items():
        d = len(items) - 1
        if not d:
            assert cells == [((), 0)]
            continue
        seen = set()
        size = 0
        for lo, w in sorted(cells, key=lambda pair: -pair[1]):
            assert 0 < w <= 2 * GRID and w & (w - 1) == 0
            assert all(-GRID <= v <= GRID - w and (v + GRID) % w == 0 for v in lo)
            s = w
            while s <= 2 * GRID:
                parent = tuple((v + GRID) // s * s - GRID for v in lo)
                assert (parent, s) not in seen
                s *= 2
            seen.add((lo, w))
            size += w**d
        assert size == (2 * GRID) ** d
    counts = Counter(t for t, *_ in data)
    print("closed groups", n, sorted(counts.items()), flush=True)


def field(x, jac=False):
    return model(x, (0, 0, 0), jac, lead=1)


def rows(n):
    return SIXS if n == 32 else SLOTS


def affine(n, blocks):
    v = []
    for j in rows(n):
        a, b, c = blocks.get(j, (0, 0, 0))
        p = Poly([W * a // (2 * GRID)])
        if b:
            p[slot(1, 0)] = W * b // (2 * GRID)
        if c:
            p[slot(0, 1)] = W * c // (2 * GRID)
        v.append(Form(p))
    return v


def refine(data, target):
    ctx.prec = 200
    n = len(data) - 1
    assert data[5] == 0
    X = [Form(W * a // SEED) for a in data]
    Form.degree = 0
    Form.certify = False
    for it in range(3):
        y, j = field(X, True)
        mat = square(n, [t.p[0] for t in flatten(j)])
        inv = (arb_mat(mat).inv() * (W * W)).mid()
        B = square(n, [v.floor().unique_fmpz() for v in inv.entries()])
        if it == 2:
            break
        diff = B * Matrix(
            n, 1, [(t.p[0] - w.p[0]) for t, w in zip(y, target, strict=True)]
        )
        for k, v in enumerate(diff.entries()):
            X[k + (k >= 5)].p[0] -= v // W
    for o in range(1, ORDER + 1):
        Form.degree = o
        y = field(X)
        co = [slot(*u) for u in pairs(o)]
        step = B * Matrix(
            [[s.p[j] - w.p[j] for j in co] for s, w in zip(y, target, strict=True)]
        )
        for i in range(n):
            for k, l in enumerate(co):
                X[i + (i >= 5)].p[l] = (-step[i, k]) // W
    Form.certify = True
    return X, B


def check(n, blocks, data):
    target = affine(n, blocks)
    X, B = refine(data, target)
    Y, J = field(X, True)
    M, R, delta = criterion([s - t for s, t in zip(Y, target, strict=True)], J, B)
    u = [t.total() for t in X]
    cur = [0] * (n - 8)
    g, d = (10, 1) if n == 32 else (77, 9)
    guard = X[0] * X[4] * g + d
    for it in range(32):
        if max(cur) > W:
            return -1
        if (2 * abs(guard.p[0]) - guard.total()) * W <= g * (
            u[4] * cur[0] + u[0] * cur[4] + cur[0] * cur[4]
        ):
            return -2
        if n == 44 and 2 * X[21].p[0] <= u[21] + cur[20]:
            return -3
        err = Matrix(n - 8, 1)
        if it:
            vals = [Radius(a) for a in u]
            for i, ss in enumerate(cur):
                vals[i + (i >= 5)].b = ss
            out = field(vals)
            err = Matrix(n - 8, 1, [v.c for v in out])
        w = (delta + R * err) * W + M * Matrix(n - 8, 1, cur)
        rr = [ceil(q, W**4) for q in w.entries()]
        if it and all(t < s for t, s in zip(rr, cur)):
            return it, int(max(ceil(10**8 * a, b) for a, b in zip(rr, cur)))
        cur = [max(t, ceil(57 * s, 50) + W // 10**21) for s, t in zip(rr, cur)]
    return -4


def examine(item):
    coords, sign, lo, w, x = item
    n = len(x) + 7
    ret = check(n, parameters(coords, sign, lo, w), x)
    if type(ret) != tuple or ret[1] >= 10**8:
        raise ValueError((coords, sign, lo, w, ret))
    return ret


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=(32, 44))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument(
        "--core",
        action="store_true",
        help="just the six-product edge for the first two coefficients",
    )
    args = ap.parse_args()
    n = args.degree
    data = records(n)
    partition(data, n)
    if args.core:
        assert n == 32
        data = [r for r in data if r[0] == (26, 23)]
    with ProcessPoolExecutor(args.jobs) as p:
        vals = []
        for j, v in enumerate(p.map(examine, data, chunksize=2), 1):
            vals.append(v)
            if j % 500 == 0:
                print(j, "verified", flush=True)
    print(
        "verified",
        len(data),
        "max steps",
        max(v[0] for v in vals),
        "max ratio times 1e8 at most",
        max(v[1] for v in vals),
    )


if __name__ == "__main__":
    run()
