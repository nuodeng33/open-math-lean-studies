"""Exact rank and common translation tests for suffix maps over F_257.

Creation order and prefix conventions follow canonical_layers.py. Uses
coefficient vectors throughout. Assertions are part of the certificate.
"""

from flint import nmod_mat, nmod_poly

from canonical_layers import charts

p = 257
x = nmod_poly([0, 1], p)


def compute(name, cut, j):
    labels = [1]
    ops = []
    V = [x]
    seed = 1

    def draw():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return seed % p

    def line(a):
        i = labels.index(a)
        ids = [k for k, d in enumerate(labels) if d < a]
        co = [draw() for _ in ids]
        y = V[i]
        for k, w in zip(ids, co):
            y = y + V[k] * w
        return y, [i] + ids, [1] + co

    for i, (a, b) in enumerate(charts[name]):
        if i == cut:
            seed = j
        f, g = line(a), line(b)
        t = a + b
        minus = None
        y = f[0] * g[0]
        if t in labels:
            minus = labels.index(t)
            y = y - V[minus]
            t = max(
                a + max([0] + [v for v in labels if v < b]),
                b + max([0] + [v for v in labels if v < a]),
            )
        labels.append(t)
        V.append(y)
        ops.append((f, g, minus))
    adj = [x**0 * draw() for _ in V]
    vs = [x**0] + V
    for i in reversed(range(cut, len(ops))):
        f, g, minus = ops[i]
        w = adj[i + 1]
        if minus is not None:
            adj[minus] -= w
        for h, (_val, ids, ws) in ((f[0], g), (g[0], f)):
            for k, (d, c) in enumerate(zip(ids, ws)):
                if k:
                    vs.append(w * h * V[d])
                adj[d] += w * h * c
    r = labels[-1]
    assert max(v.degree() for v in vs) <= r
    M = nmod_mat([[int(v[n]) for n in range(r + 1)] for v in vs], p)
    A, c = M.nullspace()
    return M.rank(), M.nrows(), [list(row) for row in A.transpose().tolist()[:c]], r


def run(name, cut, dimension, count):
    K = []
    answer = []
    for i in range(1, count + 1):
        rank, size, H, r = compute(name, cut, 1 + 13 * i)
        assert rank == size == dimension
        K += H
        d = r + 1 - nmod_mat(K, p).rank() if K else rank
        answer.append(d)
    assert answer[-1] == cut + 2
    print(name, "cut", cut, "dimension", dimension, "tangent intersections", *answer)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for args in [
        ("6A", 4, 24, 4),
        ("6B", 4, 24, 5),
        ("6C", 4, 24, 5),
        ("7", 4, 36, 8),
        ("8", 5, 44, 5),
        ("9", 4, 67, 12),
        ("10", 5, 76, 8),
        ("11I", 4, 103, 18),
        ("11II", 4, 101, 17),
        ("12", 4, 120, 24),
        ("12", 5, 114, 19),
    ]:
        run(*args)
