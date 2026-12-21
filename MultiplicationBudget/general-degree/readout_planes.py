"""No lower output plane with the required direction fields at regular general data."""

from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

from cubic_invariants import X, chart, entries, p, sizes
from readout_jets import band, lift, low

if not __debug__:
    raise RuntimeError("enable assertions")


def attestation(tag="A"):
    n = sizes[tag]
    s = entries()
    z = [X**0 * next(s) for _ in range(n)]
    cols = []
    for i in range(n):
        a = z.copy()
        a[i] += X**band
        f = chart(a, tag)
        cols.append([int(f[k + band]) for k in range(n)])
    L = Mat(cols, p).transpose().inv()
    rows = (2, 3, 5)
    Q = Mat([[int(L[i, j]) for j in low[1:]] for i in rows], p)

    def step(v):
        return Mat(
            [
                [sum(v[k] * int(L[i, j]) for k, j in enumerate(low[1:]))]
                for i in range(n)
            ],
            p,
        )

    def quadratic(v):
        t = step(v)
        f = chart([a + X**band * int(t[i, 0]) for i, a in enumerate(z)], tag)
        w = L * Mat([[-int(f[j + 2 * band])] for j in range(n)], p)
        return Mat([[w[i, 0]] for i in rows], p)

    q = Q.charpoly()
    assert q.gcd(q.derivative()) == X**0
    e = Mat([[1], [0], [0]], p)
    V = [(Q * Q + int(q[2]) * Q) * e + int(q[1]) * e, Q * e + int(q[2]) * e, e]
    D = {}
    for i in range(3):
        D[i, i] = quadratic([int(x) for x in V[i].entries()])
    for i in range(3):
        for j in range(i + 1, 3):
            D[i, j] = (
                quadratic([int(x) for x in (V[i] + V[j]).entries()]) - D[i, i] - D[j, j]
            )
    W = [
        Poly(
            [
                sum(int(v[k, 0]) for (i, j), v in D.items() if i + j == r)
                for r in range(5)
            ],
            p,
        )
        % q
        for k in range(3)
    ]

    def act(w):
        return [sum(int(Q[i, j]) * w[j] for j in range(3)) % q for i in range(3)]

    v = act(W)
    w = act(v)
    wronsk = (
        sum(
            W[i] * (v[(i + 1) % 3] * w[(i - 1) % 3] - v[(i - 1) % 3] * w[(i + 1) % 3])
            for i in range(3)
        )
        % q
    )
    assert q.gcd(wronsk) == X**0
    print("A: characteristic polynomial and cyclic determinant", q, wronsk)


if __name__ == "__main__":
    attestation()
    for tag in ("B", "C", "7", "39"):
        y, d, D = lift(tag, 2, (1, 1, 1, 1))
        n = sizes[tag]
        s = entries()
        out = chart([X**0 * next(s) for _ in range(n)], tag)
        a, b = int(out[n - 1]), int(out[n - 2])
        k = (n + 1 + 4) // 12
        Q = Mat([[int(row[j][0]) for j in low[1:]] for row in D], p)
        pivots = (
            int(
                Q[0, 1]
                + Q[0, 2] * (((2 * k - 1) * int(d[1][0]) - a) * pow(k - 1, -1, p))
            ),
            int(
                Q[1, 0]
                + Q[1, 2] * (((2 * k - 1) * int(d[2][0]) - b) * pow(k - 1, -1, p))
            ),
        )
        print(tag, "ruling derivatives", pivots)
        assert all(pivots)
