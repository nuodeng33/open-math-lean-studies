"""Integer-only check of the constant-angle branch, all orders."""
from itertools import combinations_with_replacement
from math import gcd, lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from transfers import align

LIMIT = 16000
divisors = [[] for _ in range(LIMIT+1)]
phi = list(range(LIMIT+1))
signed_rad = [1]*(LIMIT+1)
for p in range(2, LIMIT+1):
    prime = phi[p] == p
    for n in range(p, LIMIT+1, p):
        divisors[n].append(p)
        if prime:
            phi[n] -= phi[n]//p
            signed_rad[n] *= -p


def epsilon_scaled(n, m):
    return signed_rad[m]*(n//m)**2


def root_bound(n):
    # Number of elements of order dividing two, capped at eight.
    m = n
    while m%2==0:
        m //= 2
    two = 1 if n//m<=2 else 2 if n//m==4 else 4
    odd = 1+sum(1 for d in divisors[m] if abs(signed_rad[d])==d)
    return min(8,two*odd)


def viable(n,R):
    eps = lambda x: epsilon_scaled(n,x)
    branches = sorted(divisors[n], key=eps, reverse=True)
    splits = sorted((d for d in branches if d>2), key=eps)
    upper = (6*R*n*n)//phi[n]
    for j,a in enumerate(splits):
        if n*n-4*eps(branches[0])+3*eps(a)>upper:
            break
        for i,b in enumerate(splits[j:],j):
            m = lcm(a,b)
            allowed = [d for d in branches if lcm(d,m)==n]
            K = 1
            for threshold in allowed:
                K = lcm(K,threshold)
                if K==n:
                    break
            assert K==n
            bound = n*n-2*eps(allowed[0])-2*eps(threshold)+eps(a)+eps(b)
            for c in splits[i:]:
                if bound+eps(c)>upper:
                    break
                if 2*lcm(m,c)%n==0:
                    return True
    return False


def candidates():
    for n in range(3,LIMIT+1):
        R = root_bound(n)
        if viable(n,R):
            yield n,R


def exact(n, v):
    a = v[0]
    assert sum(v) == 2*n
    D = tuple(abs(n-a-z) for z in v[1:])
    count = 0
    for j in range(1,n):
        if gcd(j,n) != 1:
            continue
        r = tuple(j*i%n for i in v)
        if sum(r) != 2*n:
            continue
        count += 1
        if tuple(abs(n-r[0]-x) for x in r[1:]) != D:
            return False
    return count < phi[n]


def search(n, R):
    def weight(x):
        return epsilon_scaled(n, n//gcd(x,n))

    w = [weight(x) for x in range(n+1)]
    f = phi[n]
    for a in range(1, n//2+1):
        target = {12*n*a*j for j in (2,4,8) if j <= R}
        for b in range(a,(2*n-a)//3+1):
            if 2*(a+b) == n:
                continue
            s = n*n-w[a]-w[b]+w[a+b]
            L = 2*n-a-b
            for c in range(max(b,n-b+1), L//2+1):
                d = L-c
                if (s-w[c]-w[d]+w[a+c]+w[a+d])*f not in target:
                    continue
                if gcd(n,a,b,c,d) != 1:
                    continue
                if 2*(a+c) == n or 2*(a+d) == n:
                    continue
                if exact(n, (a,b,c,d)):
                    yield n,(a,b,c,d)


def comparisons(words):
    total = unchanged = 0
    moves = {}
    for x,y in combinations_with_replacement(words,2):
        result = align(x,y)
        if result is None:
            continue
        total += 1
        p,q = result
        if not p and not q:
            unchanged += 1
            continue
        for name,target in p+q:
            moves[name] = moves.get(name,0)+1
        print(f"pair {x} {y} via {p} {q}")
    print("steps used",sorted(moves.items()))
    print(f"total={total} unchanged={unchanged} changed={total-unchanged} unresolved=0")


if __name__ == "__main__":
    assert __debug__
    possible = list(candidates())
    print("possible moduli",len(possible),[n for n,R in possible],flush=True)
    words = [x for n,R in possible for x in search(n,R)]
    print("retained tables",len(words))
    for x in words:
        print(x)
    comparisons(words)
