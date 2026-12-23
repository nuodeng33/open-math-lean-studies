"""Cross-check the physical map, dyadic enclosures and linear defect."""

import argparse
import ctypes as ct
import os
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path
from random import Random

from flint import fmpq as Fr
from flint import fmpq_poly as Poly
from flint import fmpz_mat as Matrix

import solid44 as solver
from solid44 import N, W, pack, unpack

HOOKS = r"""
#include "solid44.cpp"
API int raw_series(const I *x, const I *y,I *out){
 failed=false;ord=DEG;
 Series a,b;
 for(int i=0;i<NC;i++){
   a.put(DEG,i,check(x[i]));b.put(DEG,i,check(y[i]));
 }
 a.err=check(x[NC]);b.err=check(y[NC]);
 // Both input polynomials have positive-degree terms in this test.
 if(!a.mag()||!b.mag()||failed)return 0;
 auto c=a*b;
 for(int i=0;i<NC;i++)out[i]=c.a[i];
 out[NC]=c.err;
 return !failed;
}
API int raw_chart(const I*x,const I*p,I*out){
 Series X[N+1],Y[N];System<Series> eq;
 if(!init(x,p,X,eq))return 0;
 ord=DEG;
 for(auto&row:jac)for(auto&q:row)q=Series();
 eq.get(X,Y,jac);
 for(int i=0;i<N;i++){
    for(int j=0;j<N;j++){
       const auto &q=jac[idx(j)][i];
       *out++=q.a[0];*out++=q.err;
    }
    *out++=Y[i].a[0];*out++=Y[i].err;
 }
 return !failed;
}
API int linear_dump(I*out){
 *out++=QJ;*out++=QP;
 for(int h=0;h<CX;h++) for(int i=0;i<N;i++)for(int j=0;j<N;j++) *out++=Bp[i][j][h];
 for(int h=0;h<NC;h++) for(int i=0;i<N;i++)for(int j=0;j<N;j++) *out++=jac[idx(j)][i].a[h];
 for(int i=0;i<N;i++)for(int j=0;j<N;j++) *out++=jac[idx(j)][i].err;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++) *out++=absi[i][j];
 for(int i=0;i<N;i++)for(int j=0;j<N;j++) *out++=defect[i][j];
 return !failed;
}"""


def call(lib, name, n, *inputs):
    hook = getattr(lib, name)
    hook.restype = ct.c_int
    hook.argtypes = [ct.c_void_p] * (1 + len(inputs))
    result = pack([0] * n)
    assert hook(*map(pack, inputs), result) == 1
    return unpack(result, n)


def monomials(maxd):
    return [(i - j, j) for i in range(maxd + 1) for j in range(i + 1)]


def divup(n, m):
    return -((-n) // m)


def toward_zero(n, m):
    return n // m if n >= 0 else -((-n) // m)


def checks_product(lib, rng):
    powers = monomials(14)
    for i in range(15):
        # Include both digit splitting and direct 256-bit multiplication.
        bx, by = [(85, 92), (108, 80), (25, 23), (100, 100), (113, 88)][i % 5]
        a = [rng.randrange(-(1 << bx), 1 << bx) for k in powers]
        b = [rng.randrange(-(1 << by), 1 << by) for k in powers]
        if i % 5 == 4:
            a[0] += 1 << 118
        u, v = rng.randrange(10**6), rng.randrange(10**6)
        coeff = {p: 0 for p in powers}
        tail = u * (sum(map(abs, b)) + v) + sum(map(abs, a)) * v
        for (r, s), x in zip(powers, a, strict=True):
            for (m, n), y in zip(powers, b, strict=True):
                if r + s + m + n > 14:
                    tail += abs(x * y)
                else:
                    coeff[r + m, s + n] += x * y
        exp = [toward_zero(x, W) for x in coeff.values()]
        exp.append(divup(tail, W) + sum(x % W != 0 for x in coeff.values()))
        got = call(lib, "raw_series", 121, [*a, u], [*b, v])
        assert got == exp, (i, got[-1], exp[-1])
    print("15 full bivariate products and rounding radii matched")


def physical(x, abc, root, upper=(0, 0, 0)):
    # Use actual products, then polynomial division by Z in Q[U].
    U = Poly([0, 1])
    A, B, C = abc
    Z = U**4 - A * U**2 - B * U - C
    h, b, j, k, v = x[:5]
    d2, d3, d5 = upper
    d = (d2 - 4 * h) / 3
    e = (d3 - 4 * v) / 3
    z = h * v + (d5 + 3 * d * e - d2 * d3) / 4
    a1, a2 = (h + 1) / 2, (h - 1) / 2
    H = (Z + a1 * U**2 + (a1 * v - z) * U) * (Z + a2 * U**2 + (z - a2 * v) * U)
    wanted = Z**2 + h * Z * U**2 + v * Z * U + z * U**3
    assert (H - wanted).degree() <= 4 and H[3] == wanted[3]
    H = wanted
    b0 = b - h * d * A - v * e + h * h * d
    j0 = j - h * d * B - z * d + h * d * v
    g = z - h * e - v * d + 2 * d * e
    r = (z * d * A + e * b0 + d * j0 - h * d * z - k) / g
    T = (H + r * Z + (b0 + (h - d) * r) * U**2 + (j0 + (v - e) * r) * U) * (
        Z + d * U**2 + e * U
    ) - (r + h * d) * H
    wanted = (
        Z**3
        + (h + d) * Z**2 * U**2
        + (v + e) * Z**2 * U
        + (z + h * e + v * d) * Z * U**3
        + b * Z * U**2
        + j * Z * U
        + k * U**3
    )
    assert (T - wanted).degree() <= 4 and T[3] == wanted[3]
    T = wanted

    def mix(i):
        return x[i] * H + x[i + 1] * Z + x[i + 2] * U**2 + x[i + 3] * U

    M, L, P, K = T + mix(6), H + x[10] * Z + x[11] * U**2 + x[12] * U, mix(13), mix(17)
    plus = (M + P + root * (L + K)) * (M - P + root * (L - K))
    minus = (M + P - root * (L + K)) * (M - P - root * (L - K))
    S = (plus - minus) / (4 * root)
    F = (plus + minus) / 2 + x[22] * S + x[23] * T + mix(24) + x[28]
    G = S + x[29] * T + mix(30) + x[34]
    Y = F * G + x[35] * T + x[36] * H
    slots = []
    while Y:
        Y, t = divmod(Y, Z)
        slots.extend(t[i] for i in range(4))
    assert len(slots) == 48 and not any(slots[45:])
    assert [slots[t] for t in (44, 43, 42, 41, 39)] == [1, 0, *upper]
    return [slots[t] for t in range(40, 2, -1) if t not in (39, 4)]


def checks_chart(lib, rng):
    def dyad(v):
        assert W % v.denominator == 0
        return int(v.numerator * (W // v.denominator))

    shapes = [(0, 0, 1), (1, 0, -1), (0, 1, 0), (1, 0, Fr(-1, 4)), (-1, Fr(1, 2), 0)]
    for abc in shapes:
        abc = list(map(Fr, abc))
        x = [Fr(rng.choice((-5, -3, -1, 1, 3, 5)), 8) for _ in range(N + 1)]
        x[5] = Fr(0)
        x[21] = Fr(1)
        q = call(
            lib,
            "raw_chart",
            2 * N * (N + 1),
            list(map(dyad, x)),
            [a for b in abc for a in (dyad(b), 0, 0)],
        )

        def test(i, j, exact, q=q, abc=abc):
            k = 2 * ((N + 1) * i + j)
            v, err = q[k : k + 2]
            assert abs(W * exact - v) <= err, (abc, i, j, exact, v, err)

        center = physical(x, abc, Fr(1))
        for i, a in enumerate(center):
            test(i, N, a)
        physical(x, abc, Fr(1), (Fr(2, 13), Fr(-1, 11), Fr(1, 7)))
        for k, j in enumerate(j for j in range(N + 1) if j != 5):
            if j == 21:
                # Affine in kappa. Use 1 and 4 to keep the split rational.
                for i, value in enumerate(physical(x, abc, Fr(2))):
                    test(i, k, (value - center[i]) / 3)
            else:
                ys = []
                for t in (-2, -1, 1, 2):
                    arg = x.copy()
                    arg[j] += t
                    ys.append(physical(arg, abc, Fr(1)))
                # Each single-variable degree is at most four.
                for i, (v, w, y, z) in enumerate(zip(*ys, strict=True)):
                    test(i, k, (v - 8 * w + 8 * y - z) / 12)
    print("5 physical shapes, 180 residuals and 6480 derivatives enclosed")


def linear(check, row):
    status, info = check.run(row)
    assert status > 0
    values = iter(call(check.lib, "linear_dump", 2 + (15 + 120 + 3) * N * N))
    qj, qr = next(values), next(values)
    assert 30 <= qj <= 54 and 22 <= qr <= 96 - qj

    def get():
        return Matrix(N, N, list(islice(values, N * N)))

    def abs_mat(t):
        return Matrix(N, N, [abs(x) for x in t.entries()])

    B = {p: get() for p in monomials(4)}
    raw = {p: get() for p in monomials(14)}
    err = get()
    size = get()
    actual = get()
    assert list(values) == []
    unit = W >> qj
    J = {}
    for p, A in raw.items():
        coeff = [
            (int(x) + unit // 2) // unit if x >= 0 else -((-int(x) + unit // 2) // unit)
            for x in A.entries()
        ]
        J[p] = Matrix(N, N, coeff)
        err += abs_mat(A - J[p] * unit)
    accum = Matrix(N, N)
    product = {p: Matrix(N, N) for p in monomials(18)}
    for (u, v), M in B.items():
        accum += abs_mat(M) * (W >> qr)
        for (d, e), A in J.items():
            product[u + d, v + e] += M * A
    assert size == accum
    for i in range(N):
        product[0, 0][i, i] -= 1 << (qj + qr)
    E = size * err
    exp = Matrix(N, N, [divup(x, W) for x in E.entries()])
    for t in product.values():
        exp += abs_mat(t) * (W >> (qj + qr))
    assert exp == actual
    print("1296 complete signed matrix convolutions matched", row[:5], "ratio", info[0])


def run(lib, row):
    check = solver.Check(lib)
    try:
        rng = Random(6971001)
        checks_product(check.lib, rng)
        checks_chart(check.lib, rng)
        if row is not None:
            linear(check, row)
    finally:
        if os.name == "nt":
            import _ctypes

            _ctypes.FreeLibrary(check.lib._handle)


def main():
    if not __debug__ or sys.byteorder != "little":
        raise RuntimeError("need assertions on little-endian CPU")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path, nargs="?")
    ap.add_argument("--row", type=int, default=0)
    ap.add_argument("--trap", action="store_true")
    args = ap.parse_args()
    row = None if args.data is None else solver.read([args.data])[args.row]
    with tempfile.TemporaryDirectory() as td:
        dest = Path(td).resolve()
        lib = dest / ("test.dll" if os.name == "nt" else "test.so")
        source = solver.SOURCE
        try:
            solver.SOURCE = dest / "check.cpp"
            solver.SOURCE.write_text(
                HOOKS.replace('"solid44.cpp"', f'"{source.as_posix()}"'),
                encoding="utf-8",
            )
            solver.compile_solid(lib, args.trap)
        finally:
            solver.SOURCE = source
        threading.stack_size(64 << 20)
        with ThreadPoolExecutor(max_workers=1) as pool:
            pool.submit(run, lib, row).result()


if __name__ == "__main__":
    main()
