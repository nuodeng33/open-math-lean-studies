"""Exact valuation matrix and signed maximal minors, one row omitted."""
from itertools import combinations
from math import isqrt


def prime(p):
    return p >= 2 and all(p % i for i in range(2,isqrt(p)+1))


def entry(n,p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**i * a * det([r[:i]+r[i+1:] for r in M[1:]])
               for i,a in enumerate(M[0]) if a)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not use -O")
    B = [0,1,35,57,87]
    D = [j-i for i,j in combinations(B,2)][1:]
    print("differences",*D)
    P = [p for p in range(2,max(D)+1) if prime(p) and any(d%p==0 for d in D)]
    M = [[entry(d,p) for d in D] for p in P]
    assert len(M) == len(D)+1
    print("prime, valuations, deleted-row minor")
    for i,p in enumerate(P):
        w = det(M[:i]+M[i+1:])
        print(p,*M[i],w)
        assert w % p
    assert abs(det(M[1:])) == 1
