"""Check the homogeneous B system and its continuous four-dimensional covering."""

import argparse
import ctypes as ct
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path

import sympy as s
from flint import arb, arb_mat, ctx, fmpq, fmpq_mpoly_ctx
from quartic_cubic import params, reduced, xx

if not __debug__:
    raise RuntimeError("Enable assertions.")

GRID = 1 << 22
HERE = Path(__file__).resolve().parent
CTX_BITS = 144


class Expr:
    def __init__(self, i):
        self.i = i

    def __add__(x, y):
        y = asexpr(y)
        if y.i == zero.i:
            return x
        if x.i == zero.i:
            return y
        return node(1, min(x.i, y.i), max(x.i, y.i))

    __radd__ = __add__

    def __neg__(x):
        if x.i == zero.i:
            return x
        return node(-1, x.i, 0)

    def __sub__(x, y):
        return x + (-asexpr(y))

    def __rsub__(x, y):
        return (-x) + y

    def __mul__(x, y):
        y = asexpr(y)
        if x.i == zero.i or y.i == zero.i:
            return zero
        if x.i == one.i:
            return y
        if y.i == one.i:
            return x
        return node(2, min(x.i, y.i), max(x.i, y.i))

    __rmul__ = __mul__

    def __pow__(x, n):
        assert isinstance(n, int) and n >= 1
        if n == 1:
            return x
        a = x ** (n // 2)
        return a * a if n % 2 == 0 else a * a * x


@lru_cache(None)
def node(op, a, b):
    v = Expr(len(tape))
    tape.append((op, a, b))
    return v


def asexpr(x):
    if isinstance(x, Expr):
        return x
    assert abs(8 * x) < 8192 and int(8 * x) == 8 * x
    return node(0, int(8 * x), 0)


def build():
    global tape, zero, one
    red = reduced()
    node.cache_clear()
    tape = [(9, i, 0) for i in range(17)]
    zero = asexpr(0)
    one = asexpr(1)
    sym = [Expr(i) for i in range(17)]
    for j, exp in enumerate((3, 6, 8, 5, 2)):
        sym[11 + j] = sym[11 + j] * sym[16] ** exp

    @lru_cache(None)
    def shape(poly):
        if not poly:
            return zero
        counts = [(sum(u[i] > 0 for u, c0 in poly), i) for i in range(16)]
        ct, pos = max(counts)
        if ct == 0:
            assert len(poly) == 1
            return asexpr(poly[0][1])
        a0 = []
        a1 = []
        for row, c0 in poly:
            if row[pos]:
                z = list(row)
                z[pos] -= 1
                a1.append((tuple(z), c0))
            else:
                a0.append((row, c0))
        return shape(tuple(a0)) + sym[pos] * shape(tuple(a1))

    def mono(g):
        return shape(tuple(s.Poly(g, *xx[:11], *params).terms()))

    out = [mono(g).i for g in red]
    head = len(tape)
    for row in red:
        out.extend(mono(s.diff(row, t)).i for t in xx[:11])
    assert len(tape) <= 2800 and len(out) == 132
    assert max(out[:11]) < head
    assert all(
        op == 0 or (op in (1, 2, -1) and 0 <= u < j and 0 <= v < j)
        for j, (op, u, v) in enumerate(tape)
        if j >= 17
    )
    # Check the actual evaluation graph in a rational polynomial ring,
    # including the independent parameter for weighted scaling.
    ring = fmpq_mpoly_ctx.get(tuple(map(str, xx[:11] + params)) + ("scale",))
    args = ring.gens()

    def convert(expr):
        return ring.from_dict(
            {
                u
                + (
                    sum(t * v for t, v in zip((3, 6, 8, 5, 2), u[11:], strict=True)),
                ): fmpq(int(q.p), int(q.q))
                for u, q in s.Poly(expr, *xx[:11], *params).terms()
                if q
            }
        )

    values = execute(tape, args, fmpq(1, 8))
    f = [convert(row) for row in red]
    assert [values[i] for i in out] == f + [
        row.derivative(j) for row in f for j in range(11)
    ]
    return tuple(tape), tuple(out), head


def execute(tape, args, half):
    values = list(args)
    for op, i, j in tape[17:]:
        if op == 0:
            u = i * half
        elif op == -1:
            u = -values[i]
        elif op == 1:
            u = values[i] + values[j]
        else:
            assert op == 2
            u = values[i] * values[j]
        values.append(u)
    return values


def library(path):
    fn = ct.CDLL(str(Path(path).resolve(strict=True))).test
    ptr = ct.c_void_p
    fn.argtypes = [ct.c_int] * 6 + [ptr] * 5 + [ct.c_int, ptr]
    fn.restype = ct.c_int
    return fn


def init(path, data):
    global source, out, args_cpp, test
    ctx.prec = CTX_BITS
    source, out, head = data
    args_cpp = (
        len(source),
        head,
        (ct.c_int * (3 * len(source)))(*(a for v in source for a in v)),
        (ct.c_int * 132)(*out),
    )
    test = library(path)


def proposal(start, center):
    # Exact tests only use the dyadics accepted inside cubic_tube.cpp.
    z = [arb(x) for x in start]
    p = [arb(x) / GRID for x in center] + [arb(1)]
    for step in range(3):
        v = execute(source, z + p, arb("0.125"))
        inv = arb_mat(11, 11, [v[i] for i in out[11:]]).inv().mid()
        if step < 2:
            dz = inv * arb_mat(11, 1, [v[i] for i in out[:11]])
            z = [(a - b).mid() for a, b in zip(z, dz.entries(), strict=True)]
    return (ct.c_double * 11)(*map(float, z)), (ct.c_double * 121)(
        *map(float, inv.entries())
    )


def check1(item):
    face, center, radii, n, seed = item
    assert 6 <= n <= 10
    table = [0] * 25
    axes = [j for j in range(5) if radii[j]]
    assert len(axes) == 4 and all(v >= 0 for v in radii)
    # Actual integer inputs to the library have denominator 2**23.
    table[::5] = [2 * v for v in center]
    for j, k in enumerate(axes):
        table[k * 5 + j + 1] = 2 * radii[k]
    assert max(map(abs, table)) < 1 << 24
    zz, b = proposal(seed, center)
    p = (ct.c_int * 25)(*table)
    info = (ct.c_double * 4)()
    status = test(n, n, max(2, n - 5), 4, *args_cpp, p, zz, b, 1, info)
    assert status == 2, (face, center, radii, n, seed, info[0], info[1], info[2])
    return face, status


def ranges(face):
    assert face in range(6)
    axis = (1, 2, 3, 3, 4, 4)[face]
    a0 = (1, -1, 1, -1, 1, -1)[face]
    box = [(0, 101 * GRID // 64), (0, GRID), (-GRID, 0), (-GRID, GRID), (-GRID, GRID)]
    box[axis] = (a0 * GRID, a0 * GRID)
    return box


def take(data):
    # A pre-order binary tree per face. The two closed halves share a facet.
    assert 13 * 101**2 >= 32 * 64**2
    rows = []
    skipped = [0] * 6

    def read(face, box):
        parts = next(data).split()
        if parts == ["s"]:
            assert 13 * box[0][0] ** 2 > 32 * box[1][1] * GRID
            skipped[face] += 1
            return
        if parts[0] == "L":
            assert len(parts) == 13
            assert all((l + r) % 2 == 0 for l, r in box)
            rows.append(
                (
                    face,
                    tuple((l + r) // 2 for l, r in box),
                    tuple((r - l) // 2 for l, r in box),
                    int(parts[1]),
                    tuple(parts[2:]),
                )
            )
            return
        assert len(parts) == 1
        idx = int(parts[0])
        assert 0 <= idx < 5
        l, r = box[idx]
        assert l < r and (l + r) % 2 == 0
        mid = (l + r) // 2
        for u in [(l, mid), (mid, r)]:
            read(face, box[:idx] + [u] + box[idx + 1 :])

    for face in range(6):
        read(face, ranges(face))
    assert next(data, None) is None
    return rows, skipped


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("library")
    parser.add_argument("--data", default=HERE / "cubic-cells.txt")
    parser.add_argument("--workers", type=int, default=1)
    opt = parser.parse_args()
    args = (opt.library, build())
    print(
        "Two divisions, four pivots, 11 rows and all 121 derivatives checked.",
        flush=True,
    )
    with Path(opt.data).open(encoding="ascii") as f:
        rows, skip = take(f)
    print(
        "Six closed partitions:",
        len(rows),
        "leaves to validate, outside cone",
        skip,
        flush=True,
    )
    assert opt.workers >= 1
    if opt.workers == 1:
        init(*args)
        done = list(map(check1, rows))
    else:
        with ProcessPoolExecutor(
            max_workers=opt.workers, initializer=init, initargs=args
        ) as pool:
            done = list(pool.map(check1, rows, chunksize=20))
    for face in range(6):
        n = sum(j == face for j, s in done)
        ng = done.count((face, 2))
        print(
            face,
            n,
            "verified,",
            ng,
            "with fourth-gate guard;",
            skip[face],
            "excluded by sign.",
        )
    print("Full coverage verified.", len(done))


if __name__ == "__main__":
    main()
