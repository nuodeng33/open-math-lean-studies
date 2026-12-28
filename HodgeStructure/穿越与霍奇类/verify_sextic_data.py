"""Small exact checks for notes 49 and 52. No external dependencies."""
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from collections import Counter
from itertools import combinations, product
from verify_pencil import det, C


def legendre(a,p):
    v=pow(a,(p-1)//2,p)
    return -1 if v==p-1 else v


def sign(n,p):
    u=[i for i in range(n) if gcd(i,n)==1]
    v=[(i*p)%n for i in u]
    assert set(v)==set(u)
    return (-1)**sum(x>y for x,y in combinations(v,2))


def inertias():
    a=F(-1,4)
    a1=(-5/(6*a))**5/6
    assert (-5/(6*a1))**5/6==-C
    assert a*a1*C==-F(3**18,2**24*5**15)
    assert C==F(3**12,2**13*5**10)**2
    z=-a*a1*C/5
    assert all(isqrt(q)**2==q for q in (z.numerator,z.denominator))
    assert 5*(1-F(23,47)**2)==21*F(20,47)**2
    assert {pow(3,k,25) for k in range(20)}=={i for i in range(25) if gcd(i,25)==1}
    assert legendre(5,3)==-1
    for p,n,v in [(23,5,5),(47,25,-5)]:
        signs=[legendre(k,p) for k in (-1,2,3,5)]
        assert signs==[-1,1,1,-1]
        assert sign(n,p)==-1 and sign(n,p)*legendre(v,p)==(1 if p==23 else -1)
        print("place",p,"symbols",signs,"permutation",sign(n,p),
              "determinant",legendre(v,p),"line",sign(n,p)*legendre(v,p))


def v(a,p):
    assert a
    n=0
    while a%p==0:
        a//=p
        n+=1
    return n


def crt(modres):
    n=prod(m for m,r in modres)
    return sum(r*(n//m)*pow(n//m,-1,m) for m,r in modres)%n


def arith():
    extra=5
    tests=[]
    for d in (21, 21, 21*59, 21*71, 21*59*71, 21):
        assert (legendre(d,23),legendre(d,47))==(-1,1)
        def lift(c,q):
            return next(i for i in range(1,q*q) if (1+c*i*i)%q==0 and (1+c*i*i)%(q*q))
        while True:
            extra+=2
            p=extra
            if any(p%a==0 for a in range(2,isqrt(p)+1)) or (10*d*23*47)%p==0:
                continue
            if legendre(-5*d,p)!=1:
                continue
            if all(r.numerator*r.denominator*(r.numerator**2-r.denominator**2)%p for r in tests):
                break
        u=crt([(23**2,lift(-5*d,23)),(47**2,lift(5*d,47)),(p*p,lift(5*d,p))])
        r=F(1-5*d*u*u,1+5*d*u*u)
        assert [v(r.numerator,t)-v(r.denominator,t) for t in (23,47,p)]==[1,-1,-1]
        assert 5*(1-r*r)==d*F(10*u,1+5*d*u*u)**2
        tests.append(r)
        print("square class",d,"extra prime",p,"u",u)


def tot(i):
    return sum(gcd(i,j)==1 for j in range(i))


def supports():
    table = []
    for line in """
1|1003,1120,0051,0600|17,-4,-30,12,5|1,12,17|2,10,15,30|204,30
2|1003,0015,0150,0501|21,-42,25,-5,1|1,25|2,6,14,42|25,21
3|1003,0015,0150,0600|25,-50,30,-6,1|1,5,15,30|2,50|30,25
4|1003,0024,0150,0501|17,-34,25,-10,2|1,25|2,10,34|25,85
5|1003,0033,0150,0501|13,-26,25,-15,3|1,25|2,15,26|25,390
6|1003,0042,0150,0501|9,-18,25,-20,4|1,25|2,6,10,18,20|25,180
7|1003,0051,0510,0600|1,-2,6,-30,25|1,25|2,10,15,30|25,30
8|1012,0006,0150,0501|25,-50,17,10,-2|1,5,17|2,50|85,25
9|1012,0015,0150,0501|21,-42,17,5,-1|1,5,17|2,6,14,42|85,21
10|1012,0060,0105,0510|25,-50,9,20,-4|1,3,5,9,20|2,50|180,25
""".strip().splitlines():
        n,slots,vec,left,right,orders=line.split("|")
        vars=[list(map(int,s)) for s in ["2000"]+slots.split(",")]
        g=list(map(int,vec.split(",")))
        assert all(3*a+b+c+d==6 for a,b,c,d in vars)
        assert sum(g)==0 and all(g) and not set(g)&set(-v for v in g)
        assert all(sum(a*b for a,b in zip(g,col))==0 for col in zip(*vars))
        rows=[[a-2,b,c] for a,b,c,d in vars[1:]]
        minors=[det([rows[i] for i in ids]) for ids in combinations(range(4),3)]
        assert gcd(*minors)==1 and all(minors) and gcd(*g)==1
        # Boundary of the projective torus where z=0:
        for missing in (1,2,3):
            assert any(v[0]==0 and v[missing]==0 for v in vars)
        for j in (1,2,3):
            assert any(v[j]==6 or v[j]==5 or (v[0]==1 and v[j]==3) for v in vars)
        m={k:sum((1 if v>0 else -1) for v in g if v%k==0) for k in range(1,max(map(abs,g))+1)}
        assert set(m.values())<=set([-1,0,1])
        a=[k for k,v in m.items() if v==1]
        b=[k for k,v in m.items() if v==-1]
        assert a==list(map(int,left.split(","))) and b==list(map(int,right.split(",")))
        assert sum(map(tot,a))==sum(map(tot,b))==21
        assert 1 in a and 2 in b
        r=lcm(*a)
        s=lcm(*(k*2 if k%2 else k//2 if k%4 else k for k in b))
        assert [r,s]==list(map(int,orders.split(",")))
        assert min(r,s)>=21 and lcm(r,s)>=85 and (r+s)//gcd(r,s)>=5
        table.append(tuple(sorted((r,s))))
    assert len(table)==10 and len(set(table))==7
    print("ten support checks, projective endpoint orders", sorted(set(table)))


if __name__=="__main__":
    inertias()
    arith()
    supports()
    print("PASS")
