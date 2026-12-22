"""Fixed three-gate space, single-mark exclusion for general degree 44.

Standalone. Run under Python 3.10+ with NumPy and python-flint.
All operations are exact modulo 1009. No coefficient files are used.
"""

from itertools import combinations
from itertools import combinations_with_replacement as cwr

import numpy as np
from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

P = 1009
INT = np.int64
DROWS = [*range(39), 40]
FREE = [4, 6, 7, *range(8, 43)]


def mat(A):
    B = np.ascontiguousarray(A, dtype=INT)
    return nmod_mat(*B.shape, memoryview(B.ravel()), P)


def null(A):
    B, n = mat(A).nullspace()
    return np.array(B.tolist(), dtype=INT)[:, :n]


def left(A):
    """Left inverse on the pivot open of a full-column-rank matrix."""
    reduced, d = mat(A.T).rref()
    assert d == A.shape[1]
    rows = [next(j for j, x in enumerate(r) if x) for r in reduced.tolist()]
    U = np.zeros((d, len(A)), dtype=INT)
    U[:, rows] = np.array(mat(A[rows]).inv().tolist(), dtype=INT)
    assert np.array_equal(U @ A % P, np.eye(d, dtype=INT))
    return U


def inverse_vander(d):
    m = [[pow(i, j, P) for j in range(d + 1)] for i in range(d + 1)]
    return np.array(mat(m).inv().tolist(), dtype=INT)


def seed():
    a = 3
    z = []
    for _ in range(43):
        a = 48271 * a % 2147483647
        z.append(a % P)
    return z


def X(i):
    return nmod_poly([0] * i + [1], P)


def polar(z):
    def form(i, basis):
        return sum(z[i + j] * B for j, B in enumerate(basis))

    E = [X(4), X(2), X(1), X(0)]
    L = X(4) + form(0, E[1:3])
    H = X(8) + form(2, [X(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    U = [H, *E[:3]]
    V = [T, H, *E]
    M = T + form(8, U)
    R = H + form(12, E[:3])
    N = form(15, U)
    K = form(19, U)
    A = M**2 - N**2 + z[23] * (R**2 - K**2)
    B = M * R - N * K
    F = A + z[24] * B + form(25, V)
    G = B + form(31, V)
    Y = F * G + form(37, V)
    return Y, L, H, F, G, E


def jets(z):
    # The output has total degree at most nine. The interpolation returns
    # the first derivative and the second derivative in the chosen direction.
    inv = inverse_vander(9)

    def directional(*ids):
        y = []
        for i in range(10):
            w = z.copy()
            for j in ids:
                w[j] += i
            Y = polar(w)[0]
            y.append([int(Y[j]) for j in range(43)])
        c = inv @ np.array(y, dtype=INT) % P
        return c[1], 2 * c[2] % P

    first, second = map(np.array, zip(*(directional(i) for i in range(43))))
    assert mat(first).rank() == 43
    assert not first[FREE][:, [39, 41, 42]].any()
    M = first[FREE][:, DROWS]
    K = null(M).T
    assert K.shape == (2, 40)
    # The linear extension off the tangent space is arbitrary.
    lift = left(M.T).T
    Hess = np.zeros((2, 38, 38), dtype=INT)
    for i, a in enumerate(FREE):
        Hess[:, i, i] = K @ second[a, DROWS] % P
    for i, j in combinations(range(38), 2):
        a, b = FREE[i], FREE[j]
        h = directional(a, b)[1] - second[a] - second[b]
        Hess[:, i, j] = Hess[:, j, i] = K @ h[DROWS] * pow(2, -1, P) % P
    return K, lift @ Hess % P @ lift.T % P


def pairing(K, H, F, E, G):
    C = [X(i) for i in range(7)] + [H * e for e in E] + [H**2]
    J = [X(i) for i in range(19)] + [X(20), F]

    def table(A, B):
        def rows(f):
            assert f.degree() <= 40 and not f[39]
            return [int(f[i]) for i in DROWS]

        return np.array([[rows(c * d) for d in B] for c in A], dtype=INT)

    W, W2 = table(C, J), table(C, C)
    assert mat(K @ table([G], C)[0].T % P).rank() == 2
    A = np.vstack([W @ k % P for k in K])
    assert A.shape == (24, 21) and mat(A).rank() == 21
    L = left(A)
    U = null(A.T).T
    B = np.vstack([U[:, :12], U[:, 12:]])
    assert B.shape == (6, 12) and mat(B).rank() == 6
    D = left(B.T).T
    N = null(B)

    def basis(s):
        # For (a,b)=(1,s), write A Z=(-s r,r).
        # The first six columns give constant r, the last three linear r.
        R = np.hstack([N, (D[:, :3] + s * D[:, 3:]) % P])
        rhs = np.vstack([-s * R, R]) % P
        Z = L @ rhs % P
        assert np.array_equal(A @ Z % P, rhs)
        return R, Z

    return W, W2, basis


def equations(K, H, W, W2, basis):
    # Rows represent B(r_i e_j-r_j e_i, r_k e_l-r_l e_k).
    pairs = list(combinations(range(12), 2))
    rows = [(i, j, k, l) for i, j in pairs for k, l in pairs if i <= k and j <= l]
    assert len(rows) == 1716
    i, j, k, l = np.array(rows).T
    quad = list(cwr(range(9), 2))
    quartic = list(cwr(range(9), 4))
    a, b = np.array(quad).T
    weights = [1] * 6 + [2] * 3
    degrees = np.array([sum(weights[u] for u in m) - 1 for m in quartic + quad])

    # Gather ordered pairs of quadratic monomials with the same product.
    groups = {q: [] for q in quartic}
    for r, m in enumerate(quad):
        for t, n in enumerate(quad):
            groups[tuple(sorted(m + n))].append((r, t))
    rr, tt = np.array([pair for g in groups.values() for pair in g]).T
    starts = np.cumsum([0] + [len(g) for g in groups.values()])[:-1]

    def sym(T):
        return (T[:, :, a, b] + (a != b) * T[:, :, b, a]) % P

    def sample(s):
        R, Z = basis(s)
        conormal = (K[0] + s * K[1]) % P
        II = (H[0] + s * H[1]) % P
        # The axes of T are test vector in C, variable of Z, output row.
        T = (W.transpose(0, 2, 1) @ Z % P).transpose(0, 2, 1).reshape(108, 40)
        U = (T @ II % P @ T.T % P).reshape(12, 9, 12, 9)
        Hess = sym(U.transpose(0, 2, 1, 3))
        product = sym(R[:, None, :, None] * R[None, :, None, :] % P)
        shift = -W2 @ conormal % P
        result = np.zeros((len(rows), len(degrees)), dtype=INT)
        for x, y, u, v, sign in (
            (i, k, j, l, 1),
            (i, l, j, k, -1),
            (j, k, i, l, -1),
            (j, l, i, k, 1),
        ):
            q = product[x, y]
            hh = q[:, rr] * Hess[u, v][:, tt]
            result[:, :495] += sign * np.add.reduceat(hh, starts, axis=1)
            result[:, 495:] += sign * q * shift[u, v, None]
        return result % P

    # The coefficients before multiplying by a and b have degree at most 7.
    samples = np.stack([sample(s) for s in range(8)])
    coef = (inverse_vander(7) @ samples.reshape(8, -1) % P).reshape(samples.shape)
    offsets = np.cumsum(degrees + 2) - degrees - 2
    M = np.zeros((3432, sum(degrees + 2)), dtype=INT)
    for e in range(8):
        mask = degrees >= e
        assert not coef[e][:, ~mask].any()
        M[:1716, offsets[mask] + e] = coef[e][:, mask]
        M[1716:, offsets[mask] + e + 1] = coef[e][:, mask]
    return M


def main():
    # Every matrix product forming the certificate reduces modulo P between
    # multiplications, with at most 108 terms. All raw sums fit in int64.
    assert 108 * (P - 1) ** 3 < 2**63
    z = seed()
    _, L, H, F, G, E = polar(z)
    h = int(H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[1] * L[2])
    assert h == 866 and z[23] and z[37] and G[20] == 1
    K, Hess = jets(z)
    print("polar rank 43, fixed-space rank 38, conormals 2")
    W, W2, basis = pairing(K, H, F, E, G)
    print("pairings rank 21, relation blocks rank 6, G pairings rank 2")
    M = equations(K, Hess, W, W2, basis)
    assert M.shape == (3432, 3300)
    r = mat(M).rank()
    print("quartic matrix", M.shape, "rank", r, "nullity", M.shape[1] - r)
    assert r == 3298
    print("PASS")


if __name__ == "__main__":
    main()
