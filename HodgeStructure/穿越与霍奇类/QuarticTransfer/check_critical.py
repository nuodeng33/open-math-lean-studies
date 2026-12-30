"""Finite-field check of the local-system comparison in Z[zeta_6].
An independent test of exponents, not a proof of algebraic equivalence.
"""
from math import isqrt
from collections import defaultdict


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(x,y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c+b*d


def norm(x):
    a,b = x
    return a*a+a*b+b*b


def test(p):
    assert p%6==1 and all(p%d for d in range(2,isqrt(p)+1))
    g = next(t for t in range(2,p) if len({pow(t,i,p) for i in range(p-1)})==p-1)
    logs = {pow(g,i,p):i for i in range(p-1)}
    unit = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

    def char(t,j=1):
        return unit[(j*logs[t%p])%6] if t%p else (0,0)

    checked = ratios = 0
    for tau in range(2,p):
        if 9*tau%p==1:
            continue
        d = 1+18*tau-27*tau*tau
        assert (d*d-64*tau)==(tau-1)*(9*tau-1)**3
        roots = [v for v in range(1,p) if (4*v*v+d*v+4*tau)%p==0]
        if len(roots)!=2:
            assert not roots
            continue
        r,s = roots
        ratios += 1
        assert ((r+s)**2*16*tau-r*s*d*d)%p==0
        push = defaultdict(lambda:(0,0))
        for x in range(2,p):
            if x!=tau:
                v = (x*x*(x-1)*pow(x-tau,-1,p))%p
                push[v] = add(push[v],char(x-tau,-2))
        key = None
        for v in range(1,p):
            a = push[v]
            b = (0,0)
            for w in range(1,p):
                b = add(b,char(w*(w-r)*(w-s)*(v-w)**2))
            assert norm(b)==p*norm(a), (p,tau,v,a,b)
            if a!=(0,0):
                if key is None:
                    key = a,b
                else:
                    c,d0 = key
                    assert mul(c,b)==mul(a,d0), (p,tau,v,a,b,key)
            checked += 1
        assert key is not None
    print(f"p={p} generator={g} tau={ratios} entries={checked}")
    return checked


if __name__ == "__main__":
    assert __debug__
    print("exact norms and pairwise proportionality in Z[zeta_6]")
    total = sum(test(p) for p in (13,19,31,37,43,61,67,73,97,109,127,181,199))
    print("entries",total)
