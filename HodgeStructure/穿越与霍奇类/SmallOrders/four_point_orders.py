"""All ordered comparisons up to exchanging the two input tables.

Only integer arithmetic. A table lists four nonzero exponents sorted at
its own modulus. Every permitted move is one application of a geometric
construction, with no transitive closure through equal signatures.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import gcd, lcm


def inputs(n):
    for a,b,c in combinations_with_replacement(range(1,n), 3):
        d = -(a+b+c) % n
        if c <= d and gcd(n,a,b,c,d) == 1:
            yield (n,(a,b,c,d))


def X(M, D, B):
    g = gcd(M, D+B, 2*D)
    assert g in (1,2)
    n = M//g
    x = ((D+B)//g, (D+B)//g, -2*D//g, -2*B//g)
    return n, tuple(sorted(i % n for i in x))


def Z(M, D, B):
    h = M//2
    return M, tuple(sorted(x % M for x in (D+h, B, -D, -B-h)))


def valid(M, D, B):
    return (M >= 4 and M % 2 == 0 and gcd(D,M) == 1 and
            B % (M//2) != 0 and (D+B) % M != 0)


def moves(n, e):
    yield (n,e), "same"
    for a in set(e):
        if e.count(a) >= 2:
            v = list(e)
            v.remove(a)
            v.remove(a)
            for b in v:
                for g in (1,2):
                    M = n*g
                    if M % 2 or g*b % 2:
                        continue
                    for D in (-g*b//2, M//2-g*b//2):
                        B = g*a-D
                        if not valid(M,D,B) or X(M,D,B) != (n,e):
                            continue
                        yield Z(M,D,B), "XZ"
                        B2 = -B-M//2
                        if valid(M,D,B2):
                            yield X(M,D,B2), "XZX"
    if n % 2 == 0:
        for a,b in product(e,e):
            if valid(n,-a,b) and Z(n,-a,b) == (n,e):
                yield X(n,-a,b), "ZX"


def signature(w, tests):
    n, e = w
    assert n >= 2 and min(e) > 0 and max(e) < n and sum(e) % n == 0
    assert gcd(n,*e) == 1
    s = tuple(sum(x*t % n for x in e)//n - 2 for t in tests)
    return tuple(abs(y) for y in s), min(s,tuple(-y for y in s))


def rows(words, L, tests):
    by_abs = defaultdict(list)
    for w in words:
        v, y = signature(w, tests)
        if min(v) == max(v):
            continue
        options = {}
        for target, kind in moves(*w):
            assert L % target[0] == 0
            v2, z = signature(target, tests)
            assert v == v2
            options.setdefault(z, (kind, target))
        by_abs[v].append((w,y,options))
    return by_abs


def run(bound):
    words = {n:list(inputs(n)) for n in range(2,bound+1)}
    print("words", sum(map(len, words.values())))
    found = Counter()
    moves_used = Counter()
    total = 0
    for n,m in combinations_with_replacement(range(2,bound+1),2):
        L = 2*lcm(n,m)
        tests = [j for j in range(1,L) if gcd(j,L) == 1]
        left = rows(words[n],L,tests)
        right = rows(words[m],L,tests)
        for v in left.keys() & right.keys():
            for (x,s,A), (y,t,B) in product(left[v],right[v]):
                if n == m and x > y:
                    continue
                total += 1
                if s == t:
                    continue
                common = A.keys() & B.keys()
                assert common, (x,y)
                z = min(common, key=lambda i: (
                    int(A[i][0] != "same")+int(B[i][0] != "same"), i))
                found[(n,m)] += 1
                moves_used[(A[z][0],B[z][0])] += 1
    print("equal nonconstant absolute signatures", total)
    print("pairs requiring a change", sum(found.values()))
    for (n,m), count in sorted(found.items()):
        print(f"orders={n},{m} resolved={count}")
    print("moves used", sorted(moves_used.items()))
    print("unresolved 0")


if __name__ == "__main__":
    assert __debug__
    run(20)
