"""Finite accounting tests for POLYNOMIAL-READOUT.md (Python -B)."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(6665)
stats = Counter()


def check(words, a, budget, H):
    # budget = Bxi*H^6/kappa, all costs in common squared units.
    n = len(words)
    assert len(a) == n+1 and len(budget) == n
    assert all(t > 0 for t in a) and max(a) <= H
    prefix = [0]
    for x in budget:
        prefix.append(prefix[-1]+x)
    marks = [i for i, w in enumerate(words) if w]
    starts = []
    ranges = []
    used = []
    z = price = jumps = 0
    pos = cur = 0
    while pos < len(marks):
        s = marks[pos]
        if cur < s:
            ranges.append((cur, s, False))
        elif cur != 0:
            stats["adjacent selected"] += 1
        starts.append(s)
        if words[s] == 2:
            stats["pure suffixes"] += 1
            price += H**2+prefix[n]-prefix[s]
            ranges.append((s, n, True))
            cur = n
            break
        j = pos
        while j+1 < len(marks):
            t = marks[j+1]
            if a[t] > 2*a[s]:
                stats["growth cuts"] += 1
                break
            if prefix[t]-prefix[s] > a[s]**2:
                stats["budget cuts"] += 1
                used.append((s, t))
                break
            j += 1
            stats["pure inside mixed"] += words[t] == 2
        u = marks[j]
        assert a[u] <= 2*a[s] and prefix[u]-prefix[s] <= a[s]**2
        price += H**2*(a[u]**2+prefix[u]-prefix[s])+a[u]**2
        assert a[u+1]**2 <= 8*a[s]**2+2*(a[u+1]-a[u])**2
        jumps += (a[u+1]-a[u])**2
        cur = u+1
        ranges.append((s, cur, True))
        pos = j+1
    if cur < n:
        ranges.append((cur, n, False))
    assert [j for l, r, _ in ranges for j in range(l, r)] == list(range(n))
    for l, r, keep in ranges:
        assert keep == any(words[l:r])
        z += a[l]**2+a[r]**2
    assert all(t <= u for (_, t), (u, _) in zip(used, used[1:]))
    assert sum(prefix[t]-prefix[s] for s, t in used) <= prefix[n]
    assert all(prefix[t]-prefix[s] > a[s]**2 for s, t in used)
    start_cost = sum(a[s]**2 for s in starts)
    assert 3*start_cost <= 4*(H*H+prefix[n])
    assert z <= 30*(H*H+prefix[n])+4*jumps
    assert price <= 24*H**2*(H*H+prefix[n])
    stats["mark words"] += 1
    stats["intervals"] += len(ranges)


def chains():
    for n in range(1, 8):
        for words in product(range(3), repeat=n):
            for h in (4, 8, 128):
                # Minimum amplitude relative to maximum can be 2^-128.
                a = [1 << rng.randint(0, h) for _ in range(n+1)]
                budget = [rng.choice((0, x*x, x*x+1, x, 3*x*x)) for x in a[:-1]]
                check(words, a, budget, 1 << h)
    check([1]*128, [3**k for k in range(129)], [0]*128, 3**128)
    check([1]*128, [1]*129, [2]*128, 1)
    assert stats["budget cuts"] and stats["growth cuts"] and stats["pure inside mixed"]


def exponents():
    for H, K, z, D in product((1, 2, 9, 10**16), (13, 71, 128),
                              (F(1, 250), F(1, 10**8)), (13, 101)):
        N = K*H**16
        xi = z/H**8
        gamma = z/H**4
        eta = z**2/(D*K**4*H**66)
        assert eta*H**2*N**4 <= z**2/D
        assert eta*N <= gamma/D
        assert eta*H**2 <= F(1, N*D)
        assert eta*H**4 <= xi/D
        assert eta*N**2 <= F(1, D)
        assert H**8*xi == z
        assert H**8/(N*xi) == 1/(K*z)
        assert H**2*H**8/xi == H**18/z
        assert gamma**2*H**8 == z*z
        stats["power checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    chains()
    exponents()
    print(dict(stats))
