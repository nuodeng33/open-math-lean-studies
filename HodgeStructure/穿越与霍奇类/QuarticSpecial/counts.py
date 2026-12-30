"""Labelled determinant multiplicities. Standard library and exact arithmetic."""
from math import comb
from fractions import Fraction as Q
from collections import Counter
from itertools import product
if not __debug__:raise SystemExit("Run without -O")

def B(n,x):
    return comb(2*n,n+x) if -n<=x<=n else 0

def A(n,x):
    q,r=divmod(comb(2*n+1,n+x)*comb(2*n+1,n+x+1),2*n+1)
    assert not r
    return q

def words(n):
    return [(x+y,x-y,(x+y)%2,A(n,x)*A(n,y))
            for x,y in product(range(-n,n+1),repeat=2)]

def single(n):
    p=h=0
    for a,b,k,v in words(n):
        term=v*B(n,a)*B(n,b)
        h+=term
        if not k:p+=term
    return h,p

def many(n,r):
    dp=Counter({(0,0,0):1})
    rows=words(n)
    for j in range(r):
        nq=Counter()
        for (u,v,mask),m in dp.items():
            for x,y,t,c in rows:
                nq[u+x,v+y,mask+(t<<j)]+=m*c
        dp=nq
    out=Counter()
    for (u,v,mask),m in dp.items():
        out[mask]+=m*B(n,u)*B(n,v)
    assert all(out[k]>0 for k in range(1<<r))
    return out

def graph(n,r,components):
    d=many(n,r)
    h=sum(d.values())
    p=sum(m for k,m in d.items() if all((k&g).bit_count()%2==0 for g in components))
    traces=[sum((-1)**((k&g).bit_count())*m for k,m in d.items())for g in range(1<<r)]
    assert all(t>0 for t in traces)
    assert sum(traces[sum(g*t for g,t in zip(components,sel))]
               for sel in product((0,1),repeat=len(components)))==p*2**len(components)
    return h,p

if __name__=="__main__":
    assert single(1)==(48,36)
    for n in range(1,9):
        h,p=single(n)
        assert graph(n,1,[1])==(h,p)
        assert h<2*p<2*h
        print("one task",n,"all",h,"proper",p,"signed trace",2*p-h)
    for c in [[],[7],[3,4],[1,2,4]]:
        h,p=graph(2,3,c)
        print("three tasks, two copies, masks",c,"all",h,"available",p)
    a=[599,1068,945,432,81]
    v=[0]*7
    for j,x in enumerate(a):
        for k,y in enumerate([4,-12,9]):
            v[j+k]+=x*y
    assert v==[3125-729,-4*729,-5*729,0,5*729,4*729,729]
    assert ((1+Q(2,3))/2)**4*(1-Q(2,3)**2)==Q(3125,11664)
    print("sharp single rate",Q(3125,11664))
