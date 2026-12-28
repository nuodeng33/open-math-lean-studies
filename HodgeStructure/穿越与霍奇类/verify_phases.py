"""Exact finite checks for the circle-family notes 66 to 77.

This program has no browser, files or network dependency. It checks the
specified recurrences, degree constants and compatibility on test grids.
Connectivity, existence of sections and their topological degrees require
the separate proofs. Run without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from math import factorial, comb
from itertools import combinations

def phase(T,phi,theta=Q(0)):
    """Note 77. T = ratio of smaller to larger radius."""
    assert 0 <= T <= 1
    a=(1-T)/3
    q=(3*phi)//1
    v=theta-Q(q,3)-T*(3*phi-q)/3
    return ((v-a)%1,v%1,(v+a+T*(3*phi-q))%1)

def shape(t):
    p=sorted(set(t))
    return tuple(sorted(b-a for a,b in zip(p,p[1:]+[p[0]+1])))

def compare():
    count=0
    for j in range(18):
        T=Q(j,17)
        for l in range(-36,73):
            phi=Q(l,36)
            v=phase(T,phi)
            x=3*phi%1
            a=(1-T)/3
            g=(a,a+T*x,a+T*(1-x))
            assert shape(v)==tuple(sorted(i for i in g if i))
            assert set(v)==set(phase(T,phi+1))
            assert set(v)==set(phase(T,phi-Q(2,3),Q(1,3)))
            if not T:
                assert set(v)=={0,Q(1,3),Q(2,3)}
            if T==1:
                other=phase(T,-phi,phi)
                assert set(v)==set(other)
                assert (Counter(v)==Counter(other))==(x==0)
            count+=1
        # A change of sector only cyclically reorders the three positions.
        for j0 in range(3):
            left=-Q(j0,3)-T/3
            limit={(left-a)%1,left%1,(left+a+T)%1}
            assert limit==set(phase(T,Q(j0+1,3)))
    assert sum(len(set(phase(Q(1),Q(j,36))))==1 for j in range(36))==3
    print("Exact angular grid and equator, including sector endpoints:",count)

def check_pairing():
    D=factorial(8)**2
    for n in range(2,9):
        points=[Q(j*j,n*n) for j in range(n)]
        # A deliberately non-cyclic index order.
        points=points[::2]+points[1::2][::-1]
        for i,j in combinations(range(1,n+1),2):
            v=Q(D,i*j)*sum((b-a)%1 for a in points[:i] for b in points[i:j])
            phase_j=Q(D,j)*sum(points[:j])
            phase_i=Q(D,i)*sum(points[:i])
            assert (v-phase_j+phase_i)%1==0
        for i,j,k in combinations(range(1,n+1),3):
            A,B,C=points[:i],points[i:j],points[j:k]
            def h(P,R):
                return Q(D,len(P)*(len(P)+len(R)))*sum(
                    (b-a)%1 for a in P for b in R)
            r=h(A,B)+h(A+B,C)-h(A,B+C)
            cyc=sum((b-a)%1+(c-b)%1-(c-a)%1 for a in A for b in B for c in C)
            assert r==Q(D,i*j*k)*cyc and r.denominator==1
    print("Phases, pair interpolation and triple coboundaries PASS")

def check_volume():
    # Direct exterior multiplication for all odd k <= 15.
    def wedge(x,y):
        if set(x)&set(y):
            return 0,()
        z=x+y
        return (-1)**sum(i>j for i,j in combinations(z,2)),tuple(sorted(z))
    for n in range(1,8):
        k=2*n+1
        W={():1}
        for _ in range(n):
            R=Counter()
            for i in range(k):
                for I,v in W.items():
                    s,J=wedge(I,((i+1)%k,i))
                    if s:
                        R[J]+=v*s
            W=R
        for i in range(k):
            I=tuple(j for j in range(k) if j!=i)
            s,J=wedge((i,),I)
            assert len(J)==k and s*W[I]==(-1)**n*factorial(n)
    # Independent character product, exact integers.
    D=1
    for k in range(1,102):
        D*=k if k%2 else 2
        assert D==factorial(k)//factorial(k//2)
        for d in range(1,k+1):
            m=k//d
            assert [v//d for v in range(k//2+1,k+1) if v%d==0]==list(range(m//2+1,m+1))
        if k in (3,5,43,85):
            print("k",k,"degree factor",D)
    assert 2*factorial(5)//factorial(2)==120

def check_mixed():
    # Test the mixed difference as a polynomial coefficient identity.
    for n in range(1,22):
        for missing in range(n+1):
            assert sum((-1)**(missing-i)*comb(missing,i)
                       for i in range(missing+1))==int(missing==0)
    for i in range(2,18):
        for j in range(1,i):
            t=Q(j,i)
            w=(2+t**3+t**-3)/4
            assert w==(1+t**3)**2/(4*t**3)
            assert w-1==(1-t**3)**2/(4*t**3)
            assert w==(2+t**-3+t**3)/4
    print("Difference cancellations through 21, rational shape tests PASS")

def check_matrix():
    def mul(M,N):
        a,b,c,d=M
        e,f,g,h=N
        return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    def sq(A):
        return mul(A,A)
    A=(1,1,0,1)
    B=(1,0,-1,1)
    X=mul(mul(A,B),A)
    Y=mul(A,B)
    assert X==(0,1,-1,0) and Y==(0,1,-1,1)
    C=mul(Y,(1,-1,0,1))
    assert mul(mul(sq(A),sq(B)),sq(C))==sq(X)==mul(Y,sq(Y))==(-1,0,0,-1)
    for d in range(1,24):
        for g in range(0,24):
            r=max(1,d+2-2*g)
            assert 6*d-r<=5*d+2*g-2
            assert (2*d-1)+(3*d-1)+2*g==5*d+2*g-2
            if d>=2*g-1:
                assert r-3*d+2*d==2-2*g
    print("Trefoil matrix image, Euler counts for d=1..23 and genus 0..23 PASS")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    compare()
    check_pairing()
    check_volume()
    check_mixed()
    check_matrix()
    print("PASS")
