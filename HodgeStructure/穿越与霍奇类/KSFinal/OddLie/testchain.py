"""Small exact tests. No packages, generated files or floating point arithmetic."""
from collections import Counter
import sys
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod


def shuffle_sign(a):
    return (-1) ** sum(x > y for x, y in combinations(a, 2))


def wedge(a):
    return [(i, shuffle_sign(i)) for i in permutations(a)]


def full_sum(n, r):
    h, t = divmod(r, n)
    return 2**r * factorial(r) * prod(n + 2*j - i + 1 for i in range(1, n+1)
                                     for j in range(1, h + (i <= t) + 1))


def minimum(n, r):
    h, t = divmod(r, n)
    return n*(2*h+1)*2*h + (8*h+6)*t + 2*t*(n-t)


def extremizer(n, r, metric):
    h, t = divmod(r, n)
    top = wedge(range(n))
    low = [(a + b, x*y*prod(metric[i] for i in S))
           for S in combinations(range(n), t) for a, x in wedge(S) for b, y in wedge(S)]
    return tuple(sorted((sum((i for i, _ in z), ()), prod(x for _, x in z))
                        for z in product(*([top]*(2*h+1) + [low]))))


def norm(T):
    return sum(a*a for _, a in T)


def shrink(T, i, j, metric):
    out = Counter()
    for x, a in T:
        if x[i] == x[j]:
            out[x[:i]+x[i+1:j]+x[j+1:]] += metric[x[i]]*a
    if not out:
        return ()
    out = sorted((x, a) for x, a in out.items() if a)
    if out and out[0][1] < 0:
        out = [(x, -a) for x, a in out]
    return tuple(out)


def test(n, r, metric):
    assert n % 2
    T = extremizer(n, r, metric)
    N = n+2*r
    size = norm(T)
    h, t = divmod(r, n)
    assert size == factorial(n)**(2*h+1)*factorial(t)**2 * len(list(combinations(range(n), t)))
    if not r:
        return
    first = [shrink(T, i, j, metric) for i, j in combinations(range(N), 2)]
    b = 2*sum(norm(U) for U in first)
    assert b == minimum(n, r)*size
    m1, t1 = divmod(r-1, n)
    target = [2*m1+1]*(n-t1)+[2*m1+3]*t1
    loss = 2*sum(a*a for U in first for x, a in U
                 if sorted(Counter(x).values()) != target)
    assert loss == (0 if not t else (n-t)*(2*h+1)*2*h*size)
    @lru_cache(maxsize=65536)
    def chain(U):
        if not U:
            return 0
        d = len(U[0][0])
        if d == n:
            assert all(a == U[0][1]*shuffle_sign(x) for x, a in U)
            return norm(U)
        return 2*sum(chain(shrink(U, i, j, metric)) for i, j in combinations(range(d), 2))
    all_paths = chain(T)
    assert all_paths == size*full_sum(n, r), (all_paths, size*full_sum(n, r))
    print(n, r, metric, b//size, loss//size, all_paths//size, chain.cache_info().currsize)
    chain.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    cases = [(3, 6), (5, 4)] if '--extended' in sys.argv else [(3, 4), (5, 2)]
    for n, R in cases:
        for metric in [(1,)*n, (1, 1)+(-1,)*(n-2)]:
            for r in range(R+1):
                test(n, r, metric)
    for n in range(3, 64, 2):
        for r in range(1, 4*n+1):
            h, t = divmod(r, n)
            diff = 2*h*(n+2)*(n-t) if t else 0
            assert full_sum(n, r) == (minimum(n, r)+diff)*full_sum(n, r-1)
    print("Integer checks passed.")
