"""Check the normalized degree-56 fold with forward coefficient blocks."""

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

import critical_39 as reverse
import tangent_ordered as forward

if not __debug__:
    raise RuntimeError("enable assertions")


def check():
    p = reverse.prime
    X = Poly([0, 1], p)
    row = reverse.slots
    unit = X**0
    z = reverse.a.copy()
    z[48] = 0
    z[50] = 53596
    saved = forward.X
    try:
        forward.X = X
        for point in (reverse.a, reverse.zero_line(13), reverse.weighted(47), z):
            x = [unit * t for t in point]
            A, output = reverse.chart(point)
            assert forward.chart(x, "39") == output
            cols = []
            for j in range(51):
                u = x.copy()
                u[j] += X**64
                c = forward.chart(u, "39")
                cols.append([int(c[64 + k]) for k in row])
            B = Mat(cols, p).transpose()
            assert B == A
        v, r = B.nullspace()
        k, s = B.transpose().nullspace()
        assert r == s == 1
        t = X**64
        path = [x[j] + t * int(v[j, 0] / v[50, 0]) for j in range(51)]
        y = forward.chart(path, "39")
        assert all(not y[64 + j] for j in row)
        a = sum(int(k[i, 0] / k[0, 0]) * int(y[128 + j]) for i, j in enumerate(row)) % p
        assert a == 45110
        print("All 51 columns agree at four points. Coefficient of order two:", a)
    finally:
        forward.X = saved


if __name__ == "__main__":
    check()
