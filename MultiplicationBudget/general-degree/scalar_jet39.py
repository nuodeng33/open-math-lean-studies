"""Independent history 39 jet check with three simultaneous formal variables.
No imports from the coefficient, interpolation, or chart scripts.
"""

P = 1009
zero = (0, 0, 0, 0)
if not __debug__:
    raise RuntimeError("enable assertions")


def inverse(a):
    return pow(a, -1, P)


def rref(rows):
    rows = [[v % P for v in r] for r in rows]
    pivots = []
    for j in range(len(rows[0])):
        k = len(pivots)
        i = next((a for a in range(k, len(rows)) if rows[a][j]), None)
        if i is None:
            continue
        r = [(v * inverse(rows[i][j])) % P for v in rows[i]]
        rows[i], rows[k] = rows[k], r
        for h, w in enumerate(rows):
            if h != k and w[j]:
                rows[h] = [(x - w[j] * y) % P for x, y in zip(w, r)]
        pivots.append(j)
    return rows, pivots


def kernel(rows):
    R, pivots = rref(rows)
    n = len(rows[0])
    cols = [j for j in range(n) if j not in pivots]
    for j in cols:
        v = [int(k == j) for k in range(n)]
        for i, h in enumerate(pivots):
            v[h] = -R[i][j] % P
        yield v


def transpose(rows):
    return list(map(list, zip(*rows, strict=True)))


def inv_mat(rows):
    n = len(rows)
    a, p = rref([u + [int(i == j) for j in range(n)] for i, u in enumerate(rows)])
    assert p == list(range(n))
    return [v[n:] for v in a]


def mv(M, v):
    return [sum(x * y for x, y in zip(row, v, strict=True)) % P for row in M]


class R(dict):
    """F_P[X,a,b,h] modulo the fifth power of the ideal (a,b,h)."""

    def __add__(self, y):
        if isinstance(y, int):
            y = {zero: y}
        out = R(self)
        for i, b in y.items():
            out[i] = (out.get(i, 0) + b) % P
            if not out[i]:
                del out[i]
        return out

    __radd__ = __add__

    def __mul__(self, y):
        if isinstance(y, int):
            return R({i: (a * y) % P for i, a in self.items() if a * y % P})
        out = {}
        for (i, a, b, c), u in self.items():
            for (j, d, e, f), v in y.items():
                if a + b + c + d + e + f > 4:
                    continue
                k = (i + j, a + d, b + e, c + f)
                out[k] = out.get(k, 0) + u * v
        return R({i: w % P for i, w in out.items() if w % P})

    __rmul__ = __mul__

    def __sub__(self, y):
        return self + (-1) * y

    def coefficients(self, t=(0, 0, 0)):
        return [self.get((i, *t), 0) for i in range(55)]


def X(i):
    return R({(i, 0, 0, 0): 1})


def combine(z, V):
    return sum((a * v for a, v in zip(z, V, strict=True)), R())


def model(z):
    E = [X(i) for i in (1, 2, 4)]
    Q = E[2] + z[0] * E[1] + z[1] * E[0]
    H = X(8) + combine(z[2:8], [X(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * Q
    V0 = [H, *E[::-1]]
    M = T + combine(z[8:12], V0)
    R0 = H + combine(z[12:15], V0[1:])
    N = combine(z[15:19], V0)
    K = combine(z[19:23], V0)
    A = M * M - N * N + z[23] * (R0 * R0 - K * K)
    B = M * R0 - N * K
    old = [*E, H, T, B, A]
    Z = (A + combine(z[24:30], old[:6])) * (B + combine(z[30:35], old[:5]))
    D0 = T + combine(z[42:46], old[:4])
    Y = (Z + combine(z[35:42], old)) * D0 + combine(z[46:], old + [Z, X(0)])
    return Y, H, Q, T, D0 + z[53], [X(0), *old[:5]]


def homogeneous(n):
    return [(i, j, n - i - j) for i in range(n + 1) for j in range(n + 1 - i)]


def series(z, U, dirs, n):
    v = z.copy()
    for mon, direction in zip(((1, 0, 0), (0, 1, 0), (0, 0, 1)), dirs):
        for i, ci in enumerate(mv(U, direction.coefficients())):
            if ci:
                v[i] = v[i] + R({(0, *mon): ci})
    for k in range(2, n + 1):
        errors = model(v)[0]
        for mon in homogeneous(k):
            for i, ci in enumerate(mv(U, errors.coefficients(mon))):
                if ci:
                    v[i] = v[i] + R({(0, *mon): P - ci})
    expect = model(z)[0]
    for mon, d in zip(((1, 0, 0), (0, 1, 0), (0, 0, 1)), dirs):
        expect = expect + R({(0, *mon): 1}) * d
    assert all(sum(j[1:]) > n for j in model(v)[0] - expect)
    return v


def run():
    seed = 1
    z = []
    for i in range(55):
        seed = (48271 * seed) % 2147483647
        z.append(R({zero: seed % P}))
    _, H, L, T, D, V = model(z)
    J = []
    for j in range(55):
        v = z.copy()
        v[j] = z[j] + R({(0, 1, 0, 0): 1})
        J.append(model(v)[0].coefficients((1, 0, 0)))
    U = inv_mat(transpose(J))
    g = U[2]
    assert all(g[i] == 0 for i in [0, 1, 2, 4]) and g[3]
    print("du on X^3, X^5, X^6, X^8:", [g[i] for i in (3, 5, 6, 8)])
    AA, BB = [X(i) - g[i] * inverse(g[3]) * X(3) for i in (6, 5)]
    a = series(z, U, [AA, BB, H], 4)[2]
    mats = []
    deg = 6
    columns = homogeneous(deg)
    for k in (2, 3, 4):
        t = [a.get((0, *mon), 0) for mon in homogeneous(k)]
        print("u Taylor", k, t)
        for mult in homogeneous(deg - k):
            row = [0] * len(columns)
            for c, mon in zip(t, homogeneous(k)):
                j = columns.index(tuple(x + y for x, y in zip(mon, mult)))
                row[j] = c
            mats.append(row)
    rank = len(rref(mats)[1])
    assert rank == 26
    print("Macaulay", len(mats), len(columns), rank)
    probes = [X(i) * L for i in (4, 2, 1)]
    top = transpose([mv(U[2:4], w.coefficients()) for w in probes])
    (K,) = kernel(top)
    direction = combine(K, probes)
    v = series(z, U, [T, direction], 2)
    M = [[v[i].get((0, *m), 0) for m in ((1, 1, 0), (0, 2, 0))] for i in (2, 3)]
    assert len(rref(M)[1]) == 2
    print("octic curvature", M)
    rows = transpose(
        [
            [e for p in V for e in mv(U[:8], (p * X(j)).coefficients())]
            for j in range(25)
        ]
    )
    k = list(kernel(rows))
    assert len(k) == 2
    assert all(not any(mv(rows, w.coefficients()[:25])) for w in (X(0), D))
    print("degree through 24", 25 - len(k), "nullity", len(k))
    print("PASS")


if __name__ == "__main__":
    run()
