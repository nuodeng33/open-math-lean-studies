"""Infinitesimal test on the pencil of degree-eight readouts."""

from itertools import combinations_with_replacement

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

from cubic_invariants import X, chart, entries, p, sizes

if not __debug__:
    raise RuntimeError("enable assertions")

low = (8, 6, 5, 3)
band = 64


def lift(kind, N, shifts=(1, 3, 7, 12), *, with_program=False):
    n = sizes[kind]
    assert sizes[kind] + 1 < band
    s = entries()
    z = [X**0 * next(s) for i in range(n)]
    a0 = chart(z, kind)

    def degree0():
        cols = []
        for i in range(n):
            a = z.copy()
            a[i] += X**band
            f = chart(a, kind)
            cols.append([int(f[k + band]) for k in range(n)])
        return Mat(cols, p).transpose()

    J0 = degree0()
    L = J0.inv()
    t = X**band
    goal = a0 + sum(X**i * t**j for i, j in zip(low, shifts))
    for j in range(1, N):
        r = goal - chart(z, kind)
        col = Mat([[int(r[j * band + k])] for k in range(n)], p)
        dx = L * col
        z = [q + t**j * int(dx[k, 0]) for k, q in enumerate(z)]
    assert not (goal - chart(z, kind)).truncate(N * band)
    J = []
    goal_actual = chart(z, kind)
    for k in range(n):
        a = z.copy()
        a[k] += t ** (2 * N)
        # Subtract the entire nominal term. Quadratic and higher
        # variations cannot reach the first N blocks after 2N.
        f = chart(a, kind) - goal_actual
        J.append([[int(f[(2 * N + j) * band + i]) for i in range(n)] for j in range(N)])
    J = [Mat([col[j] for col in J], p).transpose() for j in range(N)]
    assert J[0] == J0
    sel = Mat([[int(i == idx) for i in range(n)] for idx in [2, 3, 5]], p)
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
    d = [X**0] + [pack(z[i][j * band] for j in range(N)) for i in [2, 3, 5]]
    D = [[pack(out[j][i, k] for j in range(N)) for k in range(n)] for i in range(3)]
    if with_program:
        return y, d, D, [pack(a[j * band] for j in range(N)) for a in z]
    return y, d, D


def test(kind, N):
    y, d, D = lift(kind, N)
    n = sizes[kind]

    def vector(cols):
        return [int(q[j]) for j in range(N) for q in cols]

    hi = [k for k in range(n) if k not in low + (0, 1, 2, 4)]
    high = [vector([row[k] for row in D]) for k in hi]
    X1 = X**0
    terms = (
        [(X1, 0)]
        + list(zip(y, d))
        + [
            (y[i] * y[j], d[i] * y[j] + d[j] * y[i])
            for i, j in combinations_with_replacement(range(4), 2)
        ]
    )
    act = [
        vector(
            [
                D[i][low[k]] * a - (int(k == i + 1) - d[i + 1] * int(k == 0)) * b
                for i in range(3)
            ]
        )
        for k in range(4)
        for a, b in terms
    ]
    A = Mat(act, p)
    B = Mat(act + high, p)
    print(
        kind,
        N,
        "act",
        A.rank(),
        "total",
        B.rank(),
        "intrinsic",
        B.rank() - A.rank(),
        len(hi),
    )
    size = len(hi) + 59
    assert A.rank() == 60 and B.rank() == size
    minor = Mat([row[:size] for row in (act + high)[:-1]], p)
    return int(minor.det())


if __name__ == "__main__":
    for kind, answer in zip(
        ("A", "B", "C", "7", "39"), (30, 232, 234, 649, 821), strict=True
    ):
        det = test(kind, 36)
        print("minor modulo", p, det)
        assert det == answer
