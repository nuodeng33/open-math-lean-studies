"""Independent rank proof on the normalized coefficient charts."""

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")
p = 1009
X = Poly([0, 1], p)
low = (8, 6, 5, 3)
band = 64


def entries():
    seed = 1
    while True:
        seed = 48271 * seed % 2147483647
        yield seed % p


def ordered(z, tag):
    if tag == "A":
        u, v, w, d, e, c6, c5, c3, a, b, omega, alpha, *others = z
        H = X**8 + u * X**6 + v * X**5 + w * X**3
        T = (
            X**12
            + d * X**10
            + e * X**9
            + (w + u * e + v * d - 2 * u * v) * X**7
            + c6 * X**6
            + c5 * X**5
            + c3 * X**3
        )
        M = (T + omega * H) * (X**4 + a * X**2 + b * X) + alpha * T
        M += sum(
            g * X**j for g, j in zip(others[:8], [8, 6, 5, 4, 3, 2, 1, 0], strict=True)
        )
        q, j, n4, n2, n1, r, s = others[8:]
        N = q * T + j * H + n4 * X**4 + n2 * X**2 + n1 * X
        return (M + N) * (M - N) + r * T + s * H
    u, v, c4, w, c2, c1, c0, d, e = z[:9]
    H = X**8 + u * X**6 + v * X**5 + c4 * X**4 + w * X**3 + c2 * X**2 + c1 * X + c0
    M = X**12 + d * X**10 + e * X**9 + (w + u * e + v * d - 2 * u * v) * X**7
    M += sum(g * X**j for g, j in zip(z[9:17], [8, 6, 5, 4, 3, 2, 1, 0], strict=True))
    U = z[17] * H + z[18] * X**4 + z[19] * X**2 + z[20] * X
    V = z[22] * X**4 + z[23] * X**2 + z[24] * X + z[25]
    if tag == "B":
        return (H * (M - U - z[21]) + V) * (M + U + z[21]) + z[26] * H
    assert tag == "C"
    return H * ((M + U) * (M - U) + z[21] * H + V) + z[26] * M


def chart(z, kind):
    if kind in ("A", "B", "C"):
        return ordered(z, kind)

    def row(j, b):
        return sum(z[j + i] * v for i, v in enumerate(b))

    l, j, u, v, t6, w, t5, t3 = z[:8]
    H = X**8 + u * X**6 + v * X**5 + w * X**3
    T = (
        X**12
        + (u + l) * X**10
        + (v + j) * X**9
        + (w + u * j + v * l) * X**7
        + t6 * X**6
        + t5 * X**5
        + t3 * X**3
    )
    E = [H, X**4, X**2, X]
    V = [T, *E, X**0]
    M = T + row(8, E)
    R = H + row(12, E[1:])
    N = row(15, E)
    K = row(19, E)
    A = M * M - N * N + z[23] * (R * R - K * K)
    B = M * R - N * K
    Y = (A + z[24] * B + row(25, V)) * (B + row(31, V)) + row(
        37, V[:2] if kind == "7" else V
    )
    if kind == "7":
        return Y
    return Y * (T + row(43, V[1:])) + row(48, [A, B, H])


def parameters(kind):
    n = {"A": 32, "B": 32, "C": 32, "7": 44, "39": 56}[kind]
    rows = [3] + list(range(5, n - 1))
    idx = {
        "A": (0, 1, 2),
        "B": (0, 1, 3),
        "C": (0, 1, 3),
        "7": (2, 3, 5),
        "39": (2, 3, 5),
    }[kind]
    return rows, idx


def lift(kind, N, shifts=(1, 3, 7, 12)):
    rows, idxs = parameters(kind)
    n = len(rows)
    s = entries()
    z = [X**0 * next(s) for i in range(n)]
    a0 = chart(z, kind)

    def degree0():
        cols = []
        for i in range(n):
            a = z.copy()
            a[i] += X**band
            f = chart(a, kind)
            cols.append([int(f[k + band]) for k in rows])
        return Mat(cols, p).transpose()

    J0 = degree0()
    L = J0.inv()
    t = X**band
    goal = a0 + sum(X**i * t**j for i, j in zip(low, shifts))
    for j in range(1, N):
        r = goal - chart(z, kind)
        col = Mat([[int(r[j * band + k])] for k in rows], p)
        dx = L * col
        z = [q + t**j * int(dx[k, 0]) for k, q in enumerate(z)]
    check = goal - chart(z, kind)
    assert all(check[j * band + i] == 0 for i in rows for j in range(N))
    J = []
    goal_actual = chart(z, kind)
    for k in range(n):
        a = z.copy()
        a[k] += t ** (2 * N)
        # Subtract the unperturbed value before reading derivative blocks.
        f = chart(a, kind) - goal_actual
        J.append([[int(f[(2 * N + j) * band + i]) for i in rows] for j in range(N)])
    J = [Mat([col[j] for col in J], p).transpose() for j in range(N)]
    assert J[0] == J0
    sel = Mat([[int(i == idx) for i in range(n)] for idx in idxs], p)
    out = []
    zero = Mat([[0] * n for _ in range(3)], p)
    for j in range(N):
        x0 = sel if j == 0 else zero
        for k in range(1, j + 1):
            x0 = x0 - out[j - k] * J[k]
        out.append(x0 * L)

    def pack(a):
        return Poly([int(x) for x in a], p)

    y = [pack(goal[i + j * band] for j in range(N)) for i in low]
    d = [X**0] + [pack(z[i][j * band] for j in range(N)) for i in idxs]
    D = [
        {r: pack(out[j][i, k] for j in range(N)) for k, r in enumerate(rows)}
        for i in range(3)
    ]
    return y, d, D, z


def sample(kind):
    N = 36
    y, d, D, z = lift(kind, N)
    zz = [Poly([int(a[j * band]) for j in range(N)], p) for a in z]
    rows, _ = parameters(kind)

    def vector(cols):
        return [int(q[j]) for j in range(N) for q in cols]

    hi = [k for k in rows if k not in low]
    high = [vector([row[k] for row in D]) for k in hi]
    terms = [X**0] + y
    act = [
        vector([D[i][low[k]] * a for i in range(3)]) for k in range(4) for a in terms
    ]
    act += [vector([row[7] * y[0] for row in D])]
    C, u, v, w = d
    more = [
        zz[j]
        for j in {
            "A": (10, 20),
            "B": (2, 17),
            "C": (2, 17),
            "7": (8, 12),
            "39": (8, 12, 43),
        }[kind]
    ]
    if kind in ("7", "39"):
        more.append(zz[15] * zz[19])
    if kind == "A":
        L, F = zz[3:5]
        g2 = [C, u, L]
        g3 = [C, u, L, v, F]
        g5 = g3 + [w, u * u, L * u, L * L, u * v, u * F, L * v] + more
    else:
        g2 = [C, u]
        g3 = [C, u, v]
        g5 = [C, u, v, w, u * u] + more
    rhs = [
        vector([int(i == j) * a for i in range(3)])
        for j, ar in enumerate((g2, g3, g5))
        for a in ar
    ]
    M = Mat(act + rhs + high, p)
    size = M.nrows() - 1
    skip = {"A": 108, "B": 23, "C": 23, "7": 26, "39": 29}[kind]
    piv = [i for i in range(3 * N) if i < skip or i % 3 != 2][:size]
    assert len(piv) == size and M.rank() == size
    return int(Mat([[row[i] for i in piv] for row in (act + rhs + high)[:-1]], p).det())


if __name__ == "__main__":
    for kind, m in [("A", 961), ("B", 663), ("C", 465), ("7", 730), ("39", 547)]:
        a = sample(kind)
        print(kind, "normalized determinant modulo", p, a)
        assert a == m
