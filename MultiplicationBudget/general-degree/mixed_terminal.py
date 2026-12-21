"""The two limiting ranks and an independent polynomial check of jets at 56.

Encode t as X^57 to differentiate the exact monic output through degree
56 in X. Coefficient blocks cannot overlap in these charts.
"""

import numpy as np

from mixed_scalar import Poly, arr, chart, mat, p, vec

if not __debug__:
    raise RuntimeError("enable assertions")


def jet(z, directions, version):
    zz = [Poly([int(c)], p) for c in z]
    for j, row in enumerate(directions, 1):
        for i, u in enumerate(row):
            if u:
                zz[i][57 * j] = int(u)
    return chart(zz, version, True)[0]


def block(Y, j):
    return np.array([int(Y[57 * j + i]) for i in range(55)], dtype=np.int64)


def check(version, expected):
    seed = 1
    z = []
    for _ in range(55):
        seed = 48271 * seed % 2147483647
        z.append(seed % p)
    if version == "collision":
        z[31] = 0
    if version == "terminal":
        z[39] = z[32]
    Y, V, F, G, _L, _M = chart(z, version)
    assert Y[55] == 0 and Y[56] == 1
    assert (G - F).degree() == (16 if version == "terminal" else 24)
    J = np.array([block(jet(z, [d], version), 1) for d in np.eye(55, dtype=int)]).T
    det = int(mat(J).det())
    assert det == expected
    print(version, "Jacobian via coefficient blocks", det)
    if version != "scalar":
        return
    inv = arr(mat(J).inv())
    k = inv[48]
    H = V[2]
    row = vec(H)
    for U in [H, V[1], V[0]]:
        steps = [inv @ vec(U) % p]
        for j in range(2, 5):
            steps.append(-inv @ block(jet(z, steps, version), j) % p)
        output = jet(z, steps, version)
        assert np.array_equal(block(output, 1), vec(U))
        assert not any(np.any(block(output, j)) for j in range(2, 5))
        assert not any(q[48] for q in steps[1:])
    assert int(k @ row) % p == 0
    print("inverse jets through order four on the three old directions passed")

    # A different basis for ker k and an evaluation image of the
    # homogeneous degree-six matrix. Use a 28-point triangular grid.
    x = Poly([0, 1], p)
    basis = [x**i - x**3 * int(k[i] * pow(int(k[3]), -1, p) % p) for i in [8, 6, 5]]
    rows = []
    for i in range(1, 8):
        for j in range(1, 9 - i):
            U = basis[0] + basis[1] * i + basis[2] * j
            steps = [inv @ vec(U) % p]
            for r in range(2, 5):
                steps.append(-inv @ block(jet(z, steps, version), r) % p)
            row = [
                int(steps[m - 1][48]) * i**a * j**b % p
                for m in [2, 3, 4]
                for a in range(7 - m)
                for b in range(7 - m - a)
            ]
            rows.append(row)
    assert len(rows) == 28 and len(row) == 31 and mat(rows).rank() == 27
    print("degree-six evaluation rank via coefficient blocks", mat(rows).rank())


if __name__ == "__main__":
    for ver, expected in (("scalar", 789), ("terminal", 267), ("collision", 26)):
        check(ver, expected)
