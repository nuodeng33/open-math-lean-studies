from itertools import combinations_with_replacement as pairs
from itertools import pairwise

if not __debug__:
    raise RuntimeError("enable assertions")

from all_gcd import col, guard_h, matrix, mul, p, plus, sample, sc, vectors, x


def van(z):
    H = [0, *z[2:8][::-1], 0, 1]
    L = [0, z[1], z[0], 0, 1]
    T = mul(H, L)
    return [T, H, x(4), x(2), x(1), x(0)]


def proj(Z):
    return [Z[i] if i < len(Z) else 0 for i in [3] + list(range(5, 43))]


def rank(A):
    h = 0
    A = [row[:] for row in A]
    piv = []
    for j in range(len(A[0])):
        i = next((i for i in range(h, len(A)) if A[i][j] % p), None)
        if i is None:
            continue
        A[h], A[i] = (A[i], A[h])
        A[h] = sc(pow(A[h][j], -1, p), A[h])
        for i in range(len(A)):
            if i != h:
                A[i] = [(a - b * A[i][j]) % p for a, b in zip(A[i], A[h])]
        h += 1
        piv.append(j)
    return piv


def raw_X(z):
    """Numerator lambda times the boundary chart in SIGNATURE section 3."""
    U = van(z)
    T, H = U[:2]
    V = U[1:5]
    M = plus(T, col(z[8:12], V))
    R = plus(H, col(z[12:15], V[1:]))
    N = col(z[15:19], V)
    K = col(z[19:22], V[:3])
    t, tau, b = z[22:25]
    lam = 2 * t
    W = plus(M, sc(t, R))
    P = plus(mul(M, M), sc(-2, mul(x(1), K)), sc(-tau, mul(K, K)))
    Q = plus(mul(W, W), sc(-1, mul(N, N)))
    B = plus(Q, sc(-1, P))
    F = plus(P, sc(b, B), col(z[25:31], U))
    G = plus(B, sc(lam, col(z[31:37], U)))
    return proj(plus(mul(F, G), sc(lam, col(z[37:39], U[:2]))))


def X_matrix(z):
    """Derivative multiplied by lambda^2, by exact forward differences."""
    cols = []
    lam = 2 * z[22]
    for j in range(39):
        v = []
        for k in range(12):
            b = z[:]
            b[j] += k
            v.append(raw_X(b))
        y0 = v[0]
        w = sc(-2 * int(j == 22), y0)
        for i in range(1, 12):
            v = [plus(y, sc(-1, x)) for x, y in pairwise(v)]
            w = plus(w, sc(lam * (-1) ** (i - 1) * pow(i, -1, p), v[0]))
        cols.append(w)
    return list(map(list, zip(*cols)))


def check():
    a, _ = vectors(1763)
    V = van(a)
    Q = [mul(A, B) for A, B in pairs(V, 2)]
    W = []
    for j in (0, 1, 4):
        z = a[:]
        z[37] += j
        w = sample(matrix(z), [4])
        assert w
        print("Increment, determinant", j, w[0])
        k = w[1:]
        for B in V:
            W.append([sum((c * q for c, q in zip(k, proj(mul(A, B))))) % p for A in Q])
    piv = rank(W)
    assert len(piv) == 14
    print("Rank 14 with columns", piv)
    z, _ = vectors(1764)
    z[23] = 0
    assert z[22] and z[19] and guard_h(z)
    for key, chart in [("D", matrix), ("DX", X_matrix)]:
        w = sample(chart(z), [23])
        assert w
        prod = 1
        for q in w[1:]:
            prod = prod * q % p
        print(key, "determinant, conormal product", w[0], prod)
        assert (w[0], prod) == ((31908, 22557) if key == "D" else (36759, 20448))


if __name__ == "__main__":
    check()
