"""The quartic slopes of all eleven competing families on a cubic line."""

import numpy as np

from prefix_56 import arr, inter, ith, mat, p, paths, pivots

if not __debug__:
    raise RuntimeError("enable assertions")

TILTED = (32, 45, 47, 48, 49, 52, 53, 54, 55, 56, 57)


def degree_bound(path):
    # Degree in the raw coefficients. The left coefficients are affine.
    # A correction in the right list is at worst quadratic.
    weights = {1: 0}
    for a, b, z in path:

        def cost(h, d):
            return max([weights[h]] + [d + u for k, u in weights.items() if k < h])

        weights[z] = max(cost(a, 1) + cost(b, 2), weights.get(a + b, 0))
    return max(weights.values()) + 1


def test(i, path):
    W, s, Y = ith(path, 42, 9929)
    n = len(Y.der)
    J = inter @ Y.der.T % p
    co = inter @ Y.val % p
    Qmat = inter @ W[4].der.T % p
    piv = pivots(mat(J))
    assert len(piv) == 57
    R = arr(mat(J[:, piv]).inv())
    v = np.zeros(n, dtype=np.int64)
    v[piv] = R[:, 3]
    # all coefficients along z(t) are polynomials.
    dx = np.zeros(n, dtype=np.int64)
    seed = 42
    for j in range(n):
        if j == s[-1]:
            seed = 9929
        seed = seed * 48271 % 2147483647
        dx[j] = seed % p

    def at(t):
        _, _, Z = ith(
            path, 42, 9929, replace=dict(enumerate(((dx + t * v) % p).tolist()))
        )
        return inter @ Z.der.T @ v % p

    a = at(0)
    assert a[3] == 1 and np.count_nonzero(a) == 1
    m = degree_bound(path) - 1
    assert m + 1 < 400
    mat0 = arr(mat([[pow(r, l, p) for l in range(m + 1)] for r in range(m + 1)]).inv())
    cols = mat0 @ np.array([at(t) for t in range(m + 1)]) % p
    assert np.array_equal(
        at(426), (np.array([pow(426, j, p) for j in range(m + 1)]) @ cols) % p
    )
    w = v.copy()
    w[piv] = (-R @ cols[1]) % p
    m0 = Qmat.shape[1]
    t = (inter @ W[4].val)[3] - int(co[55]) * pow(int(14 * co[56]), -1, p)
    first = Qmat[3] @ v[:m0] % p
    second = Qmat[3] @ w[:m0] % p
    assert t % p and first and second and co[56]
    print(i, t % p, first, second, m)


if __name__ == "__main__":
    table = paths()
    print("index, centered slope, first and second derivatives, interpolation cap")
    for i in TILTED:
        test(i, table[i])
    print("PASS")
