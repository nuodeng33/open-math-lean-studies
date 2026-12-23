"""Fixed-grid check in ordinary coefficients at 32 or 44. Use Clang."""

import argparse
import ctypes as ct
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from flint import arb_mat, ctx, fmpz_mat

import quartic_power_check as source

GRID = 2**16
UNIT = 2**96
SEED = 2**47
ROOT = Path(__file__).resolve().parent


def pack(values):
    raw = b"".join(int(v).to_bytes(16, "little", signed=True) for v in values)
    buf = ct.create_string_buffer(raw)
    assert ct.addressof(buf) % 16 == 0
    return buf


def unpack(buffer, n):
    raw = buffer.raw
    return [
        int.from_bytes(raw[i : i + 16], "little", signed=True)
        for i in range(0, 16 * n, 16)
    ]


def read(n):
    rows = [
        list(map(int, x.split()))
        for x in (ROOT / f"ordinary356-{n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    assert all(len(v) == n - 3 and v[9] == 0 for v in rows)
    assert {v[0] for v in rows} == {3, 5, 6, -6}
    for side in (3, 5, 6, -6):
        lower = 0 if abs(side) == 6 else -GRID
        total = 0
        cells = [r[1:4] for r in rows if r[0] == side]
        for k, (a, b, w) in enumerate(cells):
            assert w > 0 and lower <= a <= GRID - w and -GRID <= b <= GRID - w
            for u, v, t in cells[:k]:
                assert u + t <= a or a + w <= u or v + t <= b or b + w <= v
            total += w * w
        assert total == (GRID - lower) * 2 * GRID
    return rows


def verify(lib, n, row):
    side, a, b, w, *vals = row
    nn = n - 8
    target = {abs(side): (UNIT if side > 0 else -UNIT, 0, 0)}
    u, v = [j for j in (3, 5, 6) if j != abs(side)]
    g = UNIT // (2 * GRID)
    target[u] = ((2 * a + w) * g, w * g, 0)
    target[v] = ((2 * b + w) * g, 0, w * g)
    x = pack(q * (UNIT // SEED) for q in vals)
    p = pack(
        o
        for j in range(n - 4, 2, -1)
        if j not in (n - 5, 4)
        for o in target.get(j, (0, 0, 0))
    )
    buf = pack([0] * (nn * nn))
    assert lib.proposal_jac(x, p, buf) == 1
    J = fmpz_mat(nn, nn, unpack(buf, nn * nn))
    ctx.prec = 210
    inv = (arb_mat(J).inv() * UNIT**2).mid()
    B = pack(q.floor().unique_fmpz() for q in inv.entries())
    step = lib.certify(x, p, B, buf)
    assert step > 0, (row[:4], step)
    ratio, h, v, guard = unpack(buf, 4)
    assert ratio < 10**9 and min(h, v, guard) > 0
    return step, ratio, min(h, v, guard) * 10**9 // UNIT


def run(n):
    rows = read(n)
    print("coverage checked", n, len(rows), flush=True)
    cc = os.environ.get("QFACE_CXX") or shutil.which("clang")
    if not cc:
        raise RuntimeError("Set QFACE_CXX to Clang")
    options = [
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-fno-exceptions",
        "-fno-rtti",
        "-fsanitize=undefined",
        "-fsanitize-trap=undefined",
        "-ftrapv",
    ]
    if n == 32:
        options.append("-DORDINARY_SIX")
    if os.name != "nt":
        options.append("-fPIC")
    options.extend(
        [
            "-I",
            str(Path(source.__file__).parent),
            "-dynamiclib" if sys.platform == "darwin" else "-shared",
        ]
    )
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / ("verify.dll" if os.name == "nt" else "verify.so")
        subprocess.run(
            [cc, *options, str(ROOT / "ordinary356.cpp"), "-o", str(path)],
            check=True,
            cwd=temp,
        )
        lib = ct.CDLL(str(path))
        try:
            lib.proposal_jac.argtypes = [ct.c_void_p] * 3
            lib.proposal_jac.restype = ct.c_int
            lib.certify.argtypes = [ct.c_void_p] * 4
            lib.certify.restype = ct.c_int
            for face in [3, 5, 6, -6]:
                answers = [verify(lib, n, row) for row in rows if row[0] == face]
                print(
                    "fixed",
                    face,
                    "cells",
                    len(answers),
                    "maximum steps",
                    max(v[0] for v in answers),
                    "max ratio x 1e9 <=",
                    max(v[1] for v in answers),
                    "minimum guard x 1e9 >=",
                    min(v[2] for v in answers),
                    flush=True,
                )
        finally:
            if os.name == "nt":
                from _ctypes import FreeLibrary

                FreeLibrary(lib._handle)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int, choices=(32, 44))
    run(ap.parse_args().n)
