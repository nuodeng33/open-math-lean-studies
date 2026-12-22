"""Independent integer replay of the nilpotent profiles with Clang.

Multiplications and all comparisons use the C++ fixed-point implementation.
The ball inverse proposes a preconditioner, with no accuracy hypothesis.
"""

import argparse
import ctypes as ct
import sys
from collections import defaultdict
from pathlib import Path

from flint import arb_mat, ctx, fmpz_mat

from quartic_power44 import compiled

W = 2**96


def read(n):
    grouped = defaultdict(list)
    for s in (
        Path(__file__)
        .with_name(f"nil-grades{n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        a, b, c, z, v, w, d, *x = list(map(int, s.split()))
        assert len(x) == n - 7 and x[5] == 0 and max(map(abs, x)) < 2**70
        assert a > b >= c >= 0 and (b > c or b == c == 0)
        group = tuple(i for i in (a, b, c) if i > 0)
        assert abs(z) in group
        assert (w == 0 or c) and (v == 0 or b)
        lo = [v, w][: len(group) - 1]
        grouped[group, z].append((group, z, lo, d, x))
    required = (
        [(26, 23), (26, 23, 19), (25, 18, 11), (21, 10)]
        + [(i,) for i in [3, 5, 6, 7, 9, 13, 14, 15, 17, 19, 22]]
        if n == 32
        else [(30, 23), (22, 11), (25, 6), (29, 14)]
        + [(i,) for i in [3, 5, 7, 9, 10, 13, 15, 17, 18, 19, 21, 26, 27, 31, 34]]
    )
    assert set(grouped) == {(g, i * s) for g in required for i in g for s in (-1, 1)}
    G = 2**18
    for (g, z), lines in grouped.items():
        if len(g) == 1:
            assert len(lines) == 1 and lines[0][3] == 0
            continue
        total = 0
        done = []
        for _, _, lo, d, _ in lines:
            assert d > 0 and all(-G <= v < v + d <= G for v in lo)
            # No assumption about a quadtree or aligned grid.
            for ll, k in done:
                assert any(
                    v + d <= u or u + k <= v for v, u in zip(lo, ll, strict=True)
                )
            done.append((lo, d))
            total += d ** len(lo)
        assert total == (2 * G) ** (len(g) - 1)
    return grouped


def vals(l):
    p = ct.create_string_buffer(
        b"".join(int(v).to_bytes(16, sys.byteorder, signed=True) for v in l)
    )
    assert ct.addressof(p) % 16 == 0
    return p


def value(buf, n):
    p = buf.raw
    return [
        int.from_bytes(p[i : i + 16], sys.byteorder, signed=True)
        for i in range(0, 16 * n, 16)
    ]


def geometry(items, z, lo, w):
    fixed = abs(z)
    G = 2**18
    ans = {fixed: ((1 if z > 0 else -1) * W, 0, 0)}
    for u, (j, v) in enumerate(zip([i for i in items if i != fixed], lo, strict=True)):
        ans[j] = (
            (2 * v + w) * (W // (2 * G)),
            (u == 0) * w * (W // (2 * G)),
            (u == 1) * w * (W // (2 * G)),
        )
    return ans


def estimate(lib, row):
    items, z, lo, w, data = row
    n = len(data) + 7
    N = n - 8
    slots = [i for i in range(n - 4, 2, -1) if i != 4 and i != n - 5]
    A = geometry(items, z, lo, w)
    x = vals(u * (W // 2**48) for u in data)
    p = vals(v for i in slots for v in A.get(i, [0, 0, 0]))
    out = vals([0] * (N * N))
    assert lib.proposal_jac(x, p, out) == 1
    M = fmpz_mat(N, N, value(out, N * N))
    ctx.prec = 200
    inv = (arb_mat(M).inv() * (W * W)).mid()
    B = vals(v.floor().unique_fmpz() for v in inv.entries())
    ret = lib.certify(x, p, B, out)
    return ret, value(out, 3)


def run(n, trap):
    data = read(n)
    print("independent tiling passed for", n, flush=True)
    count = 0
    with compiled(f"quartic_power{n}.cpp", trap, nil=True) as lib:
        lib.proposal_jac.argtypes = [ct.c_void_p] * 3
        lib.certify.argtypes = [ct.c_void_p] * 4
        for (items, z), group in data.items():
            checks = []
            for r in group:
                code, out = estimate(lib, r)
                assert code > 0 and 0 <= out[0] < 10**9 and min(out[1:]) > 0, (
                    r[:4],
                    code,
                    out,
                )
                checks.append(out[0])
            count += len(group)
            if len(items) > 1:
                print(
                    items,
                    z,
                    len(group),
                    "ratio per billion at most",
                    max(checks),
                    flush=True,
                )
    print("all", count, "passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("degree", type=int, choices=(32, 44))
    parser.add_argument("--trap", action="store_true")
    args = parser.parse_args()
    run(args.degree, args.trap)
