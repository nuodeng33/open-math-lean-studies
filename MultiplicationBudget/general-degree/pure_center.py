"""Integer proof of the six-product chart with U^4 = Z + AU^2 + BU + C."""

import argparse
import ctypes as ct
import os
import shutil
import subprocess
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import arb_mat, ctx, fmpz_mat

from quartic_power44 import FACES

W = 2**96
GRID = 2**16
SEED = 2**49
BASE = Path(__file__).resolve().parent


def build(n, path, *, power_line=False):
    compiler = os.environ.get("QFACE_CXX") or shutil.which("clang")
    if not compiler:
        raise RuntimeError(
            "Set QFACE_CXX to a C++17 compiler supporting signed 256-bit integers."
        )
    flags = [
        "-std=c++17",
        "-DPURE_CENTER",
        "-O3",
        "-Wall",
        "-Wextra",
        "-fno-rtti",
        "-fno-exceptions",
        "-fsanitize=undefined",
        "-fsanitize-trap=undefined",
        "-ftrapv",
    ]
    if power_line:
        flags += ["-DPOWER_LINE"]
    if os.name != "nt":
        flags += ["-fPIC"]
    flags += ["-dynamiclib" if sys.platform == "darwin" else "-shared"]
    subprocess.run(
        [compiler, *flags, str(BASE / f"quartic_power{n}.cpp"), "-o", str(path)],
        check=True,
        cwd=path.parent,
    )


def start(path):
    global lib
    lib = ct.CDLL(str(path))
    lib.proposal_jac.argtypes = [ct.c_void_p] * 3
    lib.certify.argtypes = [ct.c_void_p] * 4
    lib.proposal_jac.restype = lib.certify.restype = ct.c_int
    ctx.prec = 200


def tiling(data, n):
    assert all(
        len(row) == n - 2
        and row[10] == 0
        and 8 <= row[4] <= 64
        and max(map(abs, row[5:])) < 2**72
        for row in data
    )
    assert {r[0] for r in data} == set(range(5))
    for f, (fixed, _) in enumerate(FACES):
        lower = [0 if i == 1 else -GRID for i in range(3) if i != fixed]
        cells = [z[1:4] for z in data if z[0] == f]
        seen = set()
        total = 0
        for a, b, w in sorted(cells, key=lambda row: -row[2]):
            assert w > 0 and (w & (w - 1)) == 0
            assert all(
                lo <= i <= GRID - w and i % w == 0
                for lo, i in zip(lower, [a, b], strict=True)
            )
            up = w
            while up <= 2 * GRID:
                assert (
                    (a + GRID) // up * up - GRID,
                    (b + GRID) // up * up - GRID,
                    up,
                ) not in seen
                up *= 2
            seen.add((a, b, w))
            total += w * w
        assert total == (GRID - lower[0]) * (GRID - lower[1])
        print(
            "face",
            f,
            "closed squares",
            len(cells),
            "grid width",
            min(z[2] for z in cells),
            max(z[2] for z in cells),
            flush=True,
        )
    print(
        "adjusted scales in sixteenths",
        sorted(Counter(r[4] for r in data).items()),
        flush=True,
    )


def pack(v):
    obj = ct.create_string_buffer(
        b"".join(int(a).to_bytes(16, sys.byteorder, signed=True) for a in v)
    )
    assert ct.addressof(obj) % 16 == 0
    return obj


def unpack(obj, n):
    s = obj.raw
    return [
        int.from_bytes(s[i : i + 16], sys.byteorder, signed=True)
        for i in range(0, 16 * n, 16)
    ]


def check(row):
    f, a, b, h, sc, *x = row
    n = len(x) - 1
    j, sgn = FACES[f]
    table = [[2 * a + h, h, 0], [2 * b + h, 0, h]]
    table.insert(j, [sgn * 2 * GRID, 0, 0])
    p = pack(
        z * sc**u * (W // (2 * GRID * 16**u))
        for u, triple in enumerate(table, start=2)
        for z in triple
    )
    r = pack(t * (W // SEED) for t in x)
    out = pack([0] * (n * n))
    assert lib.proposal_jac(r, p, out) == 1
    J = fmpz_mat(n, n, unpack(out, n * n))
    inv = (arb_mat(J).inv() * (W * W)).mid()
    B = pack(y.floor().unique_fmpz() for y in inv.entries())
    code = lib.certify(r, p, B, out)
    ratio, h1, h2, k = unpack(out, 4)
    assert code > 0 and 0 <= ratio < 10**9 and min(h1, h2, k) > 0, (
        row[:5],
        code,
        ratio,
        h1,
        h2,
        k,
    )
    return code, ratio, min(h1, h2, k) * 10**12 // W


def run():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=[32])
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    data = [
        list(map(int, s.split()))
        for s in (BASE / f"pure-center{args.degree}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    tiling(data, args.degree)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / ("pure.dll" if os.name == "nt" else "pure.so")
        build(args.degree, path)
        with ProcessPoolExecutor(
            args.jobs, initializer=start, initargs=(path,)
        ) as pool:
            stats = []
            for i, q in enumerate(pool.map(check, data, chunksize=8), 1):
                stats.append(q)
                if i % 1000 == 0:
                    print(i, "checked", flush=True)
    print(
        "verified",
        len(stats),
        "maximum steps",
        max(q[0] for q in stats),
        "maximum ratio per billion",
        max(q[1] for q in stats),
        "minimum guard per trillion",
        min(q[2] for q in stats),
    )
    print("PASS")


if __name__ == "__main__":
    run()
