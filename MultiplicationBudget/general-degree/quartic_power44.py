"""Reproduce a quartic parameter cover using fixed-point integer arithmetic."""

import ctypes as ct
import os
import shutil
import subprocess
import sys
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat

BASE = Path(__file__).resolve().parent
UNIT = 2**50
GRID = 1024
# Frozen coordinate and sign. Other two coordinates in increasing order.
FACES = [(2, 1), (2, -1), (1, 1), (0, 1), (0, -1)]
Int = ct.c_longlong


@contextmanager
def compiled(source, trap, *, nil=False):
    compiler = (
        os.environ.get("QFACE_CXX") or shutil.which("clang") or shutil.which("g++")
    )
    if not compiler:
        raise RuntimeError("Set QFACE_CXX to a C++17 compiler with signed __int128.")
    flags = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-fno-exceptions", "-fno-rtti"]
    if nil:
        flags.append("-DNIL_TARGET")
    if trap:
        flags += ["-fsanitize=undefined", "-fsanitize-trap=undefined", "-ftrapv"]
    if os.name != "nt":
        flags += ["-fPIC"]
    flags += ["-dynamiclib" if sys.platform == "darwin" else "-shared"]
    with TemporaryDirectory() as d:
        path = Path(d) / ("solver.dll" if os.name == "nt" else "solver.so")
        subprocess.run(
            [compiler, *flags, str(BASE / source), "-o", str(path)], check=True, cwd=d
        )
        lib = ct.CDLL(str(path))
        try:
            lib.proposal_jac.argtypes = [ct.POINTER(Int)] * 3
            lib.certify.argtypes = [ct.POINTER(Int)] * 4
            lib.proposal_jac.restype = lib.certify.restype = ct.c_int
            yield lib
        finally:
            if os.name == "nt":
                from _ctypes import FreeLibrary

                FreeLibrary(lib._handle)


def rectangle(k, i, j, s):
    coord, sgn = FACES[k]
    axes = [a for a in range(3) if a != coord]
    p = [0] * 9
    p[3 * coord] = sgn * UNIT
    for l, (a, u) in enumerate(zip(axes, [i, j], strict=True), start=1):
        assert (0 if a == 1 else -GRID) <= u < u + s <= GRID
        p[3 * a] = (2 * u + s) * (UNIT // (2 * GRID))
        p[3 * a + l] = s * (UNIT // (2 * GRID))
    return p


def grid(data):
    """Each closed square is contained in its face. Sum areas and test all pairs."""
    assert {line[0] for line in data} == set(range(5))
    for k, (coord, _) in enumerate(FACES):
        sub = [line[:4] for line in data if line[0] == k]
        for n, (_, i, j, s) in enumerate(sub):
            rectangle(k, i, j, s)
            for _, x, y, t in sub[:n]:
                assert i + s <= x or x + t <= i or j + s <= y or y + t <= j
        assert sum(s * s for _, _, _, s in sub) == (4 if coord == 1 else 2) * GRID**2
    print("five closed faces covered", len(data), "squares", flush=True)


def nearest(x):
    n, d = int(x.numerator), int(x.denominator)
    return (2 * n * UNIT**2 + d) // (2 * d)


def check(lib, n, line):
    k, i, j, s, *a = line
    assert len(a) == n + 1 and all(abs(v) <= 2**61 for v in a)
    x = (Int * (n + 1))(*a)
    p = (Int * 9)(*rectangle(k, i, j, s))
    J = (Int * (n * n))()
    out = (Int * 4)()
    assert lib.proposal_jac(x, p, J) == 1
    # Any preconditioner works if the final test passes.
    inverse = fmpz_mat(n, n, list(J)).inv()
    w = [nearest(x) for x in inverse.entries()]
    assert all(abs(r) <= 2**61 for r in w)
    B = (Int * (n * n))(*w)
    count = lib.certify(x, p, B, out)
    assert count > 0, (line[:4], count)
    assert 0 <= out[0] < 10**9 and min(out[1:]) > 0
    return count, tuple(out)


def run(n, source, seeds, trap=False):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert ct.sizeof(Int) == 8
    data = [
        list(map(int, row.split()))
        for row in (BASE / seeds).read_text(encoding="ascii").splitlines()
    ]
    grid(data)
    with compiled(source, trap) as lib:
        for k in range(5):
            sub = [r for r in data if r[0] == k]
            entries = [check(lib, n, line) for line in sub]
            count = max(num for num, _ in entries)
            rat = max(v[0] for _, v in entries)
            guards = [min(v[i] for _, v in entries) for i in range(1, 4)]
            print(
                "face",
                k,
                "boxes",
                len(sub),
                "updates",
                count,
                "max ratio per billion",
                rat,
                "min margins in units of 2^-50",
                *guards,
                flush=True,
            )
    print("all integer checks passed")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--trap"]):
        raise RuntimeError("optional argument --trap (Clang)")
    run(36, "quartic_power44.cpp", "qface44.txt", bool(sys.argv[1:]))
