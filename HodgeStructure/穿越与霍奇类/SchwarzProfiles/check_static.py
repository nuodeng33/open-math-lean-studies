"""Integer-only check of the constant-angle branch, with orders prime to three."""
from itertools import combinations_with_replacement
from math import gcd, lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"SmallOrders"))
from four_point_orders import moves, signature

LIMIT = 4000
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


def candidates():
    for n in range(3, LIMIT+1):
        if n%3 == 0:
            continue
        R = min(8, sum(1 for j in range(n) if j*j%n == 1))
        if n > 10 and phi[n] > 35*R:
            continue
        bound = (n*n - 4*max(epsilon_scaled(n,m) for m in divisors[n])
                 + 3*min(epsilon_scaled(n,m) for m in divisors[n] if m > 2))
        if bound*phi[n] <= 6*R*n*n:
            yield n, R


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
    same = 0
    matched = 0
    for x,y in combinations_with_replacement(words,2):
        L = 2*lcm(x[0],y[0])
        tests = [j for j in range(1,L) if gcd(j,L)==1]
        A,s = signature(x,tests)
        B,t = signature(y,tests)
        if A != B:
            continue
        if s == t:
            same += 1
            continue
        def choices(word):
            out = {}
            for moved, name in moves(*word):
                assert L % moved[0] == 0
                u, z = signature(moved,tests)
                assert u == A
                out.setdefault(z, (name,moved))
            return out

        a,b = choices(x),choices(y)
        common = a.keys() & b.keys()
        assert common, (x,y)
        j = min(common, key=lambda v:(int(a[v][0]!="same")+int(b[v][0]!="same"),v))
        matched += 1
        print(f"pair {x} {y} choices {a[j]} {b[j]}")
    print(f"already aligned={same} need a change={matched} unresolved=0")


if __name__ == "__main__":
    assert __debug__
    possible = list(candidates())
    print("candidate moduli",len(possible),[n for n,_ in possible],flush=True)
    words = [x for n,R in possible for x in search(n,R)]
    print("retained tables", len(words))
    for w in words:
        print(w)
    comparisons(words)
