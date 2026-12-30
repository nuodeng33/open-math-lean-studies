"""Check all nonempty even sign-column dependencies of size <= 8.
Column convention: first coordinate tests even cardinality, the other
coordinates test whether the parity sum is constant at unit t=1,...,(p-1)/2.
"""
from math import isqrt,gcd


def sign_column(p,a,idx):
    return 1+sum((((a*t)%p-a)&1)<<i for i,t in enumerate(idx) if i)


def nullspace(p):
    idx=[a for a in range(1,(p+1)//2) if gcd(p,a)==1]
    h=len(idx)
    pivots={}
    kernel=[]
    for offset,a in enumerate(idx):
        v=sign_column(p,a,idx)
        w=1<<offset
        while v:
            i=v.bit_length()
            if i not in pivots:
                pivots[i]=v,w
                break
            u,c=pivots[i]
            v^=u
            w^=c
        else:
            kernel.append(w)
    assert len(pivots)+len(kernel)==h
    # Independent triangular pivots on both the image and the relations.
    assert all(v.bit_length()==i for i,(v,w) in pivots.items())
    assert len({w.bit_length() for w in kernel})==len(kernel)
    for w in kernel:
        v=0
        for offset,a in enumerate(idx):
            if w>>offset&1:
                v^=sign_column(p,a,idx)
        assert not v
    span=[0]
    for w in kernel:
        span += [w^x for x in span]
    return len(kernel),span[1:]


def main():
    bad=[]
    total=0
    for p in range(3,865,2):
        if any(p%q==0 for q in range(3,isqrt(p)+1,2)):
            continue
        total+=1
        defect,words=nullspace(p)
        if not words:
            continue
        minimum=min(w.bit_count() for w in words)
        print(p,defect,minimum)
        if minimum<=8:
            bad.append(p)
            assert minimum==8 and defect==3
    print('odd primes',total,'minimum <= 8 at',bad)
    assert total==149 and bad==[29]
    print('prime powers (exponent >= 2), defect, minimum if positive defect')
    for p in range(3,30,2):
        if any(p%q==0 for q in range(3,isqrt(p)+1,2)):
            continue
        n=p*p
        while n<=864:
            defect,words=nullspace(n)
            minimum=min((w.bit_count() for w in words),default=0)
            print(n,defect,minimum)
            assert not words or minimum>8
            n*=p
    # Every r by r minor of a matrix with r <= 6 has absolute value <= 216.
    # For r=7,8 group rows by whether every entry is nonzero.
    for r in (7,8):
        for full in range(r+1):
            # Full rows coincide modulo two. When r=8 all row sums are even.
            q=2**max(int(r==8),full-1)
            if r==8:
                # Non-full eight-entry rows have at most six nonzero entries.
                assert r**full*6**(r-full) <= (864*q)**2
            else:
                assert r**full*6**(r-full) <= (864*q)**2


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must stay enabled.')
    main()
