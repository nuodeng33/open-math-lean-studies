"""Second integer implementation of the binomial-curve check."""

import argparse
import ctypes as ct
import os
import shutil
import subprocess
import sys
from contextlib import contextmanager
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import arb_mat, ctx, fmpq, fmpq_poly, fmpz_mat

import nil_grades_check as native


@contextmanager
def compiled(n):
    root = Path(native.__file__).resolve().parent
    header = (root / "qface_verify.hpp").read_text(encoding="utf-8")
    old = """    for (int j = 0; j < 3; ++j)
      eq.rhs[i].a[j] = check(p[3 * i + j]);"""
    new = """    for (int j = 0; j <= DEG; ++j)
      eq.rhs[i].a[no(j)] = check(p[(DEG+1) * i + j]);
    eq.rhs[i].err = DEG+1;"""
    assert header.count(old) == 1
    src = (root / f"quartic_power{n}.cpp").read_text(encoding="utf-8")
    assert src.count('#include "qface_verify.hpp"') == 1
    src = src.replace('#include "qface_verify.hpp"', header.replace(old, new))
    with TemporaryDirectory(dir=Path.cwd()) as tmp:
        wd = Path(tmp)
        cpp = wd / "univariate.cpp"
        cpp.write_text(src, encoding="utf-8")
        out = wd / ("curve.dll" if os.name == "nt" else "curve.so")
        flags = [
            "-std=c++17",
            "-O3",
            "-DNIL_TARGET",
            "-fno-exceptions",
            "-fno-rtti",
            "-ftrapv",
            "-fsanitize=undefined",
            "-fsanitize-trap=undefined",
            "-I",
            str(root),
        ]
        if os.name != "nt":
            flags += ["-fPIC"]
        flags += ["-dynamiclib" if sys.platform == "darwin" else "-shared"]
        subprocess.run(
            [shutil.which("clang") or "clang", *flags, str(cpp), "-o", str(out)],
            cwd=wd,
            check=True,
        )
        lib = ct.CDLL(str(out))
        try:
            lib.proposal_jac.argtypes = [ct.c_void_p] * 3
            lib.proposal_jac.restype = ct.c_int
            lib.certify.argtypes = [ct.c_void_p] * 4
            lib.certify.restype = ct.c_int
            yield lib
        finally:
            if os.name == "nt":
                import _ctypes

                _ctypes.FreeLibrary(lib._handle)


def native_rhs(n, mode, lo, width):
    # Directly collect the odd binomial coefficients by descending slots.
    t = fmpq_poly([2 * lo + width, width]) / 2**19
    top = n - 5
    s = {32: 3, 44: 4}[n]
    c = fmpq(s * comb(n, top - 4), comb(n, top))
    assert c == {32: fmpq(2925, 7), 44: fmpq(18278, 7)}[n]
    w = t if mode else fmpq_poly([1])
    power = fmpq_poly([1])
    terms = {3: (fmpq_poly([mode]) if mode else 2 * t - 1)}
    for r in range(top - 4, 3, -4):
        power = power * w / c
        terms[r] = power * fmpq(s * comb(n, r), comb(n, top))
    assert all(p.degree() <= 8 for p in terms.values())
    vector = []
    for i in reversed(range(3, n - 3)):
        if i not in (top, 4):
            p = terms.get(i, fmpq_poly())
            vector.extend(int((p[k] * native.W).floor()) for k in range(9))
    assert len(vector) == 9 * (n - 8)
    return vector


def test(lib, n, mode, lo, width, data):
    d = n - 8
    x = native.vals(k * 2**48 for k in data)
    p = native.vals(native_rhs(n, mode, lo, width))
    out = native.vals([0] * (d * d))
    assert lib.proposal_jac(x, p, out) == 1
    J = fmpz_mat(d, d, native.value(out, d * d))
    ctx.prec = 225
    inv = (arb_mat(J).inv() * 2**192).mid()
    B = native.vals(z.floor().unique_fmpz() for z in inv.entries())
    code = lib.certify(x, p, B, out)
    return code, *native.value(out, 3)


def verify(n):
    assert native.W == 2**96
    path = Path(__file__).with_name(f"shift-binomial{n}.txt")
    groups = {-1: [], 0: [], 1: []}
    for line in path.read_text(encoding="ascii").splitlines():
        mode, lo, width, *x = map(int, line.split())
        assert 0 <= lo < lo + width <= 2**18 and mode in groups
        assert len(x) == n - 7 and x[5] == 0 and max(map(abs, x)) < 2**70
        groups[mode].append((lo, width, x))
    with compiled(n) as lib:
        for mode, cells in groups.items():
            assert sum(w for _, w, _ in cells) == 2**18
            for i, (lo, w, _) in enumerate(cells):
                assert all(lo + w <= a or a + b <= lo for a, b, _ in cells[:i])
            stats = []
            for lo, w, x in cells:
                ret = test(lib, n, mode, lo, w, x)
                assert ret[0] > 0 and 0 <= ret[1] < 10**9 and min(ret[2:]) > 0, (
                    n,
                    mode,
                    lo,
                    w,
                    ret,
                )
                stats.append(ret)
            print(
                "degree",
                n,
                "mode",
                mode,
                "closed cells",
                len(cells),
                "max ratio per billion",
                max(x[1] for x in stats),
                flush=True,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("degree", type=int, choices=(32, 44))
    verify(ap.parse_args().degree)
    print("PASS")
