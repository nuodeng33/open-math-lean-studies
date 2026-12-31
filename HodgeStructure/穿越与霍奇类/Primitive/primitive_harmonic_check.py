"""Exact checks in exterior-power and truncated polynomial models. No geometry."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial


def theta(b, n, j):
    return (-1) ** j * F(comb(b, j), comb(n, j))


def occupancy(b, n):
    # An occupied site is either in both columns (orthogonal) or a whole
    # symplectic pair. The contraction is deletion of one occupied site.
    weights = {}
    for idx in combinations(range(b + n), b):
        j = sum(t >= b for t in idx)
        weights[idx] = theta(b, n, j) * factorial(j) * factorial(b - j)
    for idx in combinations(range(b + n), b - 1):
        z = sum(weights[tuple(sorted(idx + (k,)))]
                for k in range(b + n) if k not in idx)
        assert z == 0, (b, n, idx, z)
    # Send each of the first b V sites to minus its twin A site.
    value = 0
    for idx, c in weights.items():
        if idx[-1] < 2 * b and len({t % b for t in idx}) == b:
            value += c * (-1) ** sum(t >= b for t in idx)
    assert value == factorial(b) * F(n + 1, n - b + 1)
    assert theta(b, n, 0) * b - theta(b, n, 1) == b + F(b, n)
    for factor in [1, 2]:
        a, v = b * factor, n * factor
        h = F(17, 11)
        for s, target in [(h / (2 * a), 1), (h / (2 * v), 0)]:
            assert 2 * a * v * s / (h * (v - a)) - F(a, v - a) == target


def beta(p, m):
    # Q[H,t]/(H^(m+1),t^(p+1)). The key is the H exponent.
    def mul(f, deg1, g, deg2):
        out = {}
        for i, c in f.items():
            for j, d in g.items():
                k = i + j
                if k <= m and deg1 + deg2 - k <= p:
                    out[k] = out.get(k, 0) + c * d
        return {k: z for k, z in out.items() if z}

    f = {j: theta(p, m, j) for j in range(p + 1)}
    out = f
    for j in range(m - p):
        out = mul(out, p + j, {0: 1, 1: 1}, 1)
    assert not mul(out, m, {0: 1, 1: 1}, 1)
    assert mul(out, m, f, p) == {
        m: (-1) ** p * F(m + 1, (m - p + 1) * comb(m, p))}


if __name__ == "__main__":
    assert __debug__
    cnt = 0
    for b in range(1, 6):
        for n in range(b + 1, 10):
            occupancy(b, n)
            cnt += 1
    cnt2 = 0
    for m in range(2, 43):
        for p in range(1, m // 2 + 1):
            beta(p, m)
            cnt2 += 1
    print("exact occupancy pairs", cnt, "exact primitive and norm checks", cnt2)