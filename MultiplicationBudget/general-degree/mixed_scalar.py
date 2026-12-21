"""Inverse-branch derivatives for the scalar remainder at degree 56.

Exact finite-field computation. Products, rows and parameter positions
are zero-based. Each chart coefficient has total degree at most 14.
"""

import numpy as np
from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
x = Poly([0, 1], p)


def field_poly(v):
    return Poly([int(i) for i in v], p)


def chart(z, version="scalar", series=False):
    if not series:
        z = list(map(int, z))
    assert len(z) == 55

    def lin(i, B):
        return sum(q * w for q, w in zip(B, z[i : i + len(B)], strict=True))

    X = x
    S = X**2
    Q = S**2
    E = [Q, S, X]
    H = X**8 + lin(0, [X**j for j in [6, 5, 4, 3, 2, 1]])
    L = Q + lin(6, [S, X])
    M = Q + lin(8, [S, X])
    T = H * L
    P0 = (T + H * z[10] + lin(11, E)) * M
    V = [P0, T, H, *E, X**0]

    def middle(i):
        return (P0 + lin(i, V[1:-1])) * (T + lin(i + 5, V[2:-1]))

    if version == "collision":
        left = P0 + lin(14, V[1:-1])
        right = T + lin(19, V[2:-1])
        a = lin(23, V[1:-1])
        b = (1 - z[23]) * H + lin(28, E)
        A = left * right + z[31] * a * b
        B = left * b + right * a
    else:
        assert version in ("scalar", "terminal")
        A = middle(14)
        B = middle(23) - A
    if version == "scalar":
        F = A + B * z[32] + lin(33, V)
        G = A + B * z[40] + lin(41, V)
        w = lin(48, V)
    else:
        F = A + B * z[32] + lin(33, V[:-1])
        G = A + B * z[39] + lin(40, V[:-1])
        w = lin(46, [A, B, *V])
    Y = F * G + w
    return Y, V, F, G, L, M


def vec(Y):
    return np.array([int(Y[i]) for i in range(55)], dtype=np.int64)


def mat(a):
    return Mat(a.tolist() if isinstance(a, np.ndarray) else a, p)


def arr(a):
    return np.array(a.tolist(), dtype=np.int64)


def kernel(A):
    B, d = mat(A).nullspace()
    return arr(B)[:, :d].T


def inter(n):
    return arr(mat([[pow(i, j, p) for j in range(n + 1)] for i in range(n + 1)]).inv())


I = inter(14)
J = inter(28)
R = inter(42)


def lin(c, B):
    return sum(int(t) * w for t, w in zip(c, B, strict=True))


def get(seed=1):
    z = []
    for _ in range(55):
        seed = (48271 * seed) % 2147483647
        z.append(seed % p)
    z = np.array(z, dtype=np.int64)
    Y, V, F, G, _L, M = chart(z)
    assert Y.degree() == 56 and Y[56] == 1 and Y[55] == 0
    assert (G - F).degree() == 24 and z[48]

    def vals(d):
        return np.array([vec(chart((z + t * d) % p)[0]) for t in range(15)])

    jac = np.array([I[1] @ vals(d) % p for d in np.eye(55, dtype=np.int64)]).T
    assert mat(jac).det() == 789
    print("Jacobian determinant", int(mat(jac).det()))
    invJ = arr(mat(jac).inv())
    k = invJ[48]

    def coeff(U):
        a = invJ @ vec(U) % p
        b = -invJ @ (I[2] @ vals(a) % p) % p
        jets = (
            J[:4]
            @ np.array([vec(chart((z + t * a + t * t * b) % p)[0]) for t in range(29)])
            % p
        )
        assert np.array_equal(jets[1], vec(U))
        assert not np.any(jets[2])
        c = -invJ @ jets[3] % p
        y4 = (
            R[4]
            @ np.array(
                [
                    vec(chart((z + t * a + t * t * b + t**3 * c) % p)[0])
                    for t in range(43)
                ]
            )
            % p
        )
        return int(b[48]), int(c[48]), int(-k @ y4 % p)

    def testline(B, c):
        assert len(B) == 2
        forms = inter(3) @ np.array([coeff(B[0] + t * B[1]) for t in range(4)]) % p
        f = field_poly(forms[:, 0])
        g = field_poly(forms[:, 1])
        assert f.degree() == 2 and g.degree() == 3 and f.gcd(g).degree() == 1
        print(c, "pair", f, g, "gcd", f.gcd(g))

    P0, T, H, Q, S, X, _unit = V
    assert int(k[3]) == 946 and [int(k @ vec(v)) % p for v in V] == [
        1,
        0,
        0,
        0,
        0,
        0,
        0,
    ]
    hb = [X**8, X**6, X**5, X**3]

    def nullbasis(A, B):
        U0 = np.array([vec(v) for v in B])
        return [lin(c, B) for c in kernel(A @ U0.T % p)]

    hb = nullbasis(k[None, :], hb)
    assert len(hb) == 3

    def mon(n):
        return [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]

    grid = mon(4)
    obs = np.array([coeff(hb[0] + i * hb[1] + j * hb[2]) for i, j in grid])
    evals = mat([[pow(i, a, p) * pow(j, b, p) % p for a, b in grid] for i, j in grid])
    cp = arr(evals.inv()) @ obs % p
    assert not any(coeff(H)) and not any(coeff(T))
    for d in [6]:
        cols = mon(d)
        rows = []
        for m in [2, 3, 4]:
            for r, q in mon(d - m):
                v = [0] * len(cols)
                for (i, j), a in zip(grid, cp[:, m - 2], strict=True):
                    if a:
                        assert i + j <= m
                        v[cols.index((i + r, j + q))] = int(a)
                rows.append(v)
        rank = mat(rows).rank()
        print("Macaulay", d, len(rows), len(cols), rank)
        assert (len(rows), len(cols), rank) == (31, 28, 27)
    DH = np.zeros_like(jac)
    for i, j in enumerate([6, 5, 4, 3, 2, 1]):
        DH[j, i] = 1
    K = [k]
    for i in range(3):
        K.append((-K[-1] @ DH @ invJ) % p)
    K = np.array(K)
    print("orbit rank", mat(K).rank())
    assert mat(K).rank() == 4
    assert not any(np.any(K[1:] @ vec(q) % p) for q in V)
    H6, H5, H3 = [int(H[i]) for i in [6, 5, 3]]
    hb = [
        X**12 + X**10 * H6 + X**9 * H5 + X**7 * H3,
        X**10 + X**7 * H5,
        X**9 + X**7 * H6,
        X**6,
        X**5,
        X**3,
    ]
    U1 = nullbasis(K, hb)
    print("T null", len(U1))
    assert len(U1) == 2
    testline(U1, "T")
    A0 = K @ np.array([vec(M * v) for v in [H, Q, S, X]]).T % p
    assert mat(A0).det() == 129
    print("P rank,det", mat(A0).rank(), int(mat(A0).det()))
    Zs = [
        P0 * T,
        T * T,
        P0 * H,
        P0 * Q,
        P0 * S,
        P0 * X,
        T * H,
        T * S,
        T * X,
        H * H,
        H * S,
        H * X,
        X**6,
        X**5,
        X**3,
        *V,
    ]
    Zm = np.vstack([K @ np.array([vec(v * q) for q in Zs]).T % p for v in V])
    assert mat(np.array([vec(q) for q in Zs])).rank() == 22
    assert not any(np.any(K @ vec(f * v) % p) for v in V for f in [F, G])
    assert mat(Zm).rank() == 20
    print("V2 kernel", len(kernel(Zm)))
    print("PASS")
    return z, invJ, K, Zs, Zm


if __name__ == "__main__":
    get()
