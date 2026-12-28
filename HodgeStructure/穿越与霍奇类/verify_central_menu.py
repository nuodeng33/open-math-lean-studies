"""Integral tensor and coverage checks for notes 83, 84, 88, 92.
These check finite arithmetic, not the theorems about algebraic cycles.
"""
from itertools import product
from fractions import Fraction as F
from math import comb, prod
from random import Random


def parity_rank(rows):
    rows=list(rows)
    basis={}
    for v in rows:
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v^=basis[k]
    return len(basis)


def pfaff2(form):
    rows=list(form)
    v=(1<<len(rows))-1
    while v:
        i=(v&-v).bit_length()-1
        w=rows[i]&v
        if not w:
            return 0
        j=(w&-w).bit_length()-1
        v&=~((1<<i)|(1<<j))
        bits=v
        while bits:
            t=bits&-bits
            bits^=t
            b=t.bit_length()-1
            m=rows[b]
            if (m>>j)&1:
                rows[b]^=rows[i]
            if (m>>i)&1:
                rows[b]^=rows[j]
    return 1


def verify_mod2():
    rng=Random(2111)
    total=0
    for r in range(1,12):
        # A symplectic space of dimension 2r. Row zero is the fixed vector h.
        for j in range(90):
            h=1+2*(j%2)
            X=[h]+[rng.getrandbits(2*r) for _ in range(2*r-1)]
            if j%7==0:
                X[-1]=h
            def pairing(x,y):
                return sum((((x>>(2*i))&1)*((y>>(2*i+1))&1)+
                            ((y>>(2*i))&1)*((x>>(2*i+1))&1))
                           for i in range(r))%2
            A=[sum(pairing(x,y)<<i for i,y in enumerate(X)) for x in X]
            assert pfaff2(A)==int(parity_rank(X)==2*r)
            # Expand the first slot against all possible partners.
            sign=0
            for i in range(1,2*r):
                if (A[0]>>i)&1:
                    ids=[v for v in range(1,2*r) if v!=i]
                    sub=[sum(((A[t]>>v)&1)<<a for a,v in enumerate(ids)) for t in ids]
                    sign^=pfaff2(sub)
            assert sign==pfaff2(A)
            total+=1
    print("Symplectic parity tests",total,"including singular cases")


def central():
    for f in range(1,31):
        g=2*f
        for k in range(11):
            r=21-2*k
            double=prod(range(1,r+1,2))
            # An upper matching with 2k primitive inputs and r copies of h.
            assert double*g**((r+1)//2)//g**(11-k)%2==1
            # Arbitrary matchings on the r remaining slots.
            for p in range(r//2+1):
                assert (2*g**(r-p)//g**(11-k))%2==0
                assert (g**k*g**(r-p))%g**11==0
        d=3*g**11//2
        # Equation (13) with positive integers for adjacent degrees.
        hits=[(i,j,z) for i,j,z in product(range(1,4),range(1,4),range(-5,6,2))
              if g**2*(g**10*z//2)**2 < g**22*i*j <= d*d]
        assert {abs(z) for i,j,z in hits}=={1}
    assert 2**11==2048 and 3*2**10==3072 and comb(21,2)==210
    print("Central exponents: f=1..30, k=0..10, all partial matching sizes PASS")


def allocations(n,m):
    if m==1:
        yield n,
        return
    for i in range(n+1):
        for t in allocations(n-i,m-1):
            yield (i,)+t


def menu():
    for n in range(1,9):
        k=2*n+1
        for m in range(1,7):
            pts=[sorted(F(1,2*(k-2*i)) for i in ell) for ell in allocations(n,m)]
            assert len(pts)==comb(n+m-1,m-1)
            assert [max(z) for z in zip(*pts)]==[
                F(1,2*(k-2*(n//s))) for s in range(m,0,-1)]
    print("Order statistics n=1..8, menu length 1..6 PASS")


def clip(g,r):
    # g may contain zero-length arcs. A cell of the compactified simplex.
    assert sum(g)==1 and sum(x>0 for x in g)>=r
    s=sorted(g+[F(0)],reverse=True)
    b=F(1,r)-s[r]/(2*r)
    lam=F(1)
    for x in s:
        if x==0:
            break
        candidate=b/x
        if sum(min(b,candidate*y) for y in g) >= 1:
            break
        lam=max(lam,candidate)
    else:
        raise AssertionError
    p=sum(lam*x>=b for x in g)
    if sum(min(b,lam*x) for x in g)<1:
        lam=(1-p*b)/sum(x for x in g if lam*x<b)
    out=[min(b,lam*y) for y in g]
    assert sum(out)==1
    assert all((x==0)==(y==0) for x,y in zip(g,out))
    assert (max(out)==F(1,r))==(s[r]==0)
    assert all(u<=F(1,r) for u in out)
    accum=[F(0)]
    for x,y in zip(g,out):
        accum.append(accum[-1]+y-x)
    assert accum[-1]==0
    mid=sum(x*y for x,y in zip(g,accum))
    return [(v,x-mid) for v,x in zip(out,accum) if v]


def gaps():
    total=0
    rng=Random(123)
    for k in range(3,17):
        for n in range(1,(k-1)//2+1):
            r=k-2*n
            for _ in range(15):
                g=[rng.randint(1,101) for _ in range(rng.randint(r,k))]
                g=[F(x,sum(g)) for x in g]
                out=clip(g,r)
                assert out[1:]+out[:1]==clip(g[1:]+g[:1],r)
                assert out==clip([F(0)]+g+[F(0)],r)
                total+=1
    print("Exact clipping, rotations and collapsed edges:",total,"PASS")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify_mod2()
    central()
    menu()
    gaps()
    print("PASS")
