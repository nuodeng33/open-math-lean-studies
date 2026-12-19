"""Exact weight & support bounds for GRAM.md and HEIGHT.md."""

from fractions import Fraction
from math import prod

from gram import graph, slots

if not __debug__:
    raise RuntimeError("Enable assertions")


def weight(poly, ws):
    v = {sum(a * b for a, b in zip(e, ws + [0], strict=True)) for e in poly.to_dict()}
    assert len(v) == 1
    return int(v.pop())


def mincost(cost):
    # Assignment dual potentials. The final two assertions are a full
    # lower and upper certificate even with the absent entries restored.
    n = len(cost)
    huge = 10**7
    u, v, p, way = ([0] * (n + 1) for _ in range(4))
    for i in range(1, n + 1):
        p[0] = i
        curr = 0
        best = [huge] * (n + 1)
        used = [False] * (n + 1)
        while p[curr]:
            used[curr] = True
            row = p[curr]
            delta, nxt = huge, -1
            for j in range(1, n + 1):
                if not used[j]:
                    diff = cost[row - 1][j - 1] - u[row] - v[j]
                    if diff < best[j]:
                        best[j], way[j] = diff, curr
                    if best[j] < delta:
                        delta, nxt = best[j], j
            assert nxt > 0
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                else:
                    best[j] -= delta
            curr = nxt
        while curr:
            prev = way[curr]
            p[curr] = p[prev]
            curr = prev
    assert sorted(p[1:]) == list(range(1, n + 1))
    assert all(
        u[i + 1] + v[j + 1] <= c
        for i, row in enumerate(cost)
        for j, c in enumerate(row)
    )
    assert all(cost[p[j] - 1][j - 1] == u[p[j]] + v[j] < 1000 for j in range(1, n + 1))
    return sum(u[1:]) + sum(v[1:])


def check(k):
    subs, eq = graph(k)
    if k == "A":
        w = [
            2,
            3,
            5,
            2,
            3,
            6,
            7,
            9,
            2,
            3,
            4,
            4,
            8,
            10,
            11,
            12,
            13,
            14,
            15,
            16,
            4,
            8,
            12,
            14,
            15,
            20,
            24,
        ]
    else:
        w = [2, 3, 4, 5, 6, 7, 8, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 4, 8, 10, 11]
        w += [12, 16, 18, 19, 20, 24] if k == "B" else [16, 20, 22, 23, 24, 20]
    W = [weight(f, w) for f in subs]
    T = [weight(f, W) for f in eq]
    out = [32 - i for i in slots]
    delta = sum(T) - sum(W)
    C = Fraction(prod(T), prod(W))
    assert delta == sum(out) - sum(w) and C == Fraction(prod(out), prod(w))
    A = [
        [(r - s if f.derivative(j) else None) for j, s in enumerate(W)]
        for r, f in zip(T, eq, strict=True)
    ]
    assert all(u is None or u == 0 or u >= 2 for row in A for u in row)
    h = int(sum(max(map(sum, f.to_dict())) - 1 for f in eq) // 2)
    lam = 4 if k == "A" else 2
    mat = [
        [10000 if c is None else 0 if not c else min(0, c - lam) for c in row]
        for row in A
    ]
    lower = mincost(mat) + lam * (h + 1)
    limit = max(delta // 2, delta - lower) + 4
    wt = 2 * limit
    H = int(wt * C)
    assert (lower, limit, H, int(2 * (delta // 2 + 4) * C)) == {
        "A": (51, 113, 611949220, 454900305),
        "B": (44, 117, 172424083, 120844229),
        "C": (48, 97, 57970979, 44225283),
    }[k]
    print(
        k,
        "delta",
        delta,
        "price",
        lam,
        "bound",
        lower,
        "cutoff",
        limit,
        "target",
        H,
        "weighted-only",
        int(2 * (delta // 2 + 4) * C),
    )


if __name__ == "__main__":
    for key in "ABC":
        check(key)
