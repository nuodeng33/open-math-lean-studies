"""The fourth-root direction and the rank-three test for the line of history 55.
Place beside quartic_monodromy.py or pass its directory as the first argument.
"""

import sys

import numpy as np

if not __debug__:
    raise RuntimeError("enable assertions")
if len(sys.argv) > 1:
    sys.path.insert(0, sys.argv[1])

from prefix_56 import arr, inter, ith, mat, p, paths, pivots
from quartic_monodromy import TILTED, degree_bound


def root(y):
    """Monic polynomial part of the fourth root at infinity."""
    ip = pow(4, -1, p)
    c = np.zeros(15, dtype=np.int64)
    c[14] = 1
    w = y * pow(int(y[56]), -1, p) % p
    for j in range(13, -1, -1):
        v = np.convolve(c, c) % p
        c[j] = (w[j + 42] - (np.convolve(v, v) % p)[j + 42]) * ip % p
    return c


def check(i, path):
    W, s, Y = ith(path, 42, 9929)
    J = inter @ Y.der.T % p
    co = inter @ Y.val % p
    T = inter @ W[4].der.T % p
    rhs = np.zeros(J.shape[1], dtype=np.int64)
    rhs[: T.shape[1]] = T[3]
    r = pivots(mat(J))
    assert len(r) == 57
    lift = arr(mat(J[:, r]).inv())
    dt = rhs[r] @ lift % p
    assert not np.count_nonzero((dt @ J - rhs) % p)
    test = int(dt[:15] @ root(co) % p)
    assert dt[3] and ((test == 0) == (i in (49, 55)))
    print(i, dt[3], test)
    if i != 49:
        return

    generators = np.eye(57, dtype=np.int64)[[5, 6, 7]]
    for row in generators:
        row[3] = -int(row @ dt) * pow(int(dt[3]), -1, p) % p
    seed = 42
    z = np.zeros(J.shape[1], dtype=np.int64)
    for j in range(len(z)):
        if j == s[-1]:
            seed = 9929
        seed = seed * 48271 % 2147483647
        z[j] = seed % p
    d = degree_bound(path)
    coeff = arr(
        mat([[pow(j, k, p) for k in range(d + 1)] for j in range(d + 1)]).inv()
    )[2]

    def quadratic(row):
        v = np.zeros(J.shape[1], dtype=np.int64)
        v[r] = lift @ row % p
        assert not np.count_nonzero((J @ v - row) % p)
        vals = []
        for j in range(d + 1):
            w, _, y = ith(
                path, 42, 9929, replace=dict(enumerate(((z + j * v) % p).tolist()))
            )
            vals.append(((inter @ w[4].val)[3] - dt @ (inter @ y.val % p)) % p)
        return int(np.array(vals, dtype=np.int64) @ coeff % p)

    v = np.array([quadratic(row) for row in generators])
    q = np.array([[quadratic(x + y) for y in generators] for x in generators])
    hessian = mat((q - v - v[:, None]) % p)
    assert int(hessian.det()) == 556
    print("49 Hessian, cap", d, "determinant", hessian.det())


if __name__ == "__main__":
    table = paths()
    for i in TILTED:
        check(i, table[i])
    print("PASS")
