"""Finite checks for the ten rows. Uses only Python integers and itertools."""
from collections import Counter
from math import gcd, lcm

ROWS = [(6,8),(6,12),(4,12),(6,10),(4,5),(3,5),(6,7),(6,9),(6,16),(6,11)]

def units(n):
    return [a for a in range(n) if gcd(a,n)==1]

def data(k,n):
    m=lcm(k,n)
    d=len(units(n))//2
    signs={}
    for a in units(n):
        for b in units(k):
            e=[(m*a//n-m*b//k)%m,m*b//k,m*b//k,(-m*a//n-m*b//k)%m]
            assert all(0<x<m for x in e)
            assert sum(e)%m==0 and gcd(*e,m)==1
            # Geometric character x -> zeta_n x and v -> zeta_k v.
            # Holomorphic forms x^(r-1) dx / v^j have r=a, -j=b modulo n,k.
            h=sum(1 for r in range(-n,n+1) if (r-a)%n==0 and abs(k*r)<(k-b)*n)
            assert h==sum((-x)%m for x in e)//m-1
            signs[a,b]=h
    for (a,b),h in signs.items():
        assert signs[n-a,b]==h
        assert signs[a,k-b]+h==2
    assert len(signs)==4*d
    for b in units(k):
        values=[signs[a,b] for a in units(n) if 2*a<n]
        assert values.count(1)==1
        if d==2:
            assert sum(values) in (1,3)
    return m,d,len(signs)

def translate():
    # A mixed Q is std2 in the first factor; a pure P is std2 in the second.
    # The first two coordinates are weights of the derived torus.
    # The third is the Hodge circle weight after tensoring by the opposite elliptic line.
    P=[(0,-1,1),(0,1,1)]
    Q=[(-1,0,-1),(1,0,1)]
    Lbar=-1
    occ=Counter((p[0]+q[0],p[1]+q[1],p[2]+q[2]+Lbar) for p in P for q in Q)
    for a,b,w in list(occ):
        occ[-a,-b,-w]+=1
    target=Counter((a,b,a) for a in [-1,1] for b in [-1,1] for _ in range(2))
    assert occ==target
    assert all(2*p+2*q+4*e==0 for p,q,e in [(2,0,-1),(0,2,-1),(-2,0,1),(0,-2,1)])
    print('cross terms: 8 weights, two std2 x std2, four determinant evaluations')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable Python assertions.')
    count=0
    for index,(k,n) in enumerate(ROWS,start=1):
        m,d,c=data(k,n)
        assert d==[2,2,2,2,2,2,3,3,4,5][index-1]
        count+=c
        print(index,k,n,'cyclic order',m,'real degree',d,'primitive pairs',c)
    assert count==108
    print(count,'paired indices across ten rows')
    translate()
