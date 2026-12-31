"""Finite arithmetic cross-check via the exterior slide.
No use of Littlewood--Richardson branching.  D can be trivial or can have a
reflection in any number of coordinates, independent of O(U) or coupled to
its determinant. Both kinds of orientation ambiguity are included.
"""
from math import comb
from functools import lru_cache

if not __debug__:raise RuntimeError("Assertions required")

@lru_cache(None)
def count(d,j,z):
    if not 0<=j<=d:return 0,0
    n=comb(d,j)
    diff=sum((-1)**m*comb(z,m)*comb(d-z,j-m)
             for m in range(max(0,j-d+z),min(j,z)+1))
    return (n+diff)//2,(n-diff)//2

@lru_cache(None)
def end(d,z,j,k,parity=1):
    a,b=count(d,j,z)
    c,e=count(d,k,z)
    return a*c+b*e if parity==1 else a*e+b*c

def sample(a,v,r,z,mode):
    # SO(U) x <rho>, O(U) x <rho>, or O(U) acting on D by rho^det
    d=a-r;u=v+r;w=v+a
    def pair(n,m):
        if n<0 or m<0 or n>w or m>w:return 0
        v0=sum(end(d,z,n-k,m-k)for k in range(u+1))
        if mode=='O':return v0
        return v0+sum(end(d,z,n-k,m-u+k,1 if mode=='SO' else -1)
                      for k in range(u+1))
    def F(t):return pair(t,t)-pair(t+1,t-1) if t>=0 else 0
    def g(j):return end(d,z,j,j)-end(d,z,j+1,j-1)
    h=[F(t)for t in range(w+2)]
    assert h[w+1]==0
    assert h[a]-(h[a-1] if a else 0)==int(r==0)
    assert h[v]-h[v+1]==int(r==0)
    assert h[u]-h[u+1]==1
    assert h[:w+1]==list(reversed(h[:w+1]))
    assert max(t for t in range(a+1)if h[t]>(h[t-1]if t else 0))==d
    for t in range(w+2):
        if t>d or t*2<u or w-t>d:
            assert h[t]==sum(g(j)for j in range(max(0,t-u),min(d,t)+1))
    return h

def odd(a,v,r,z):
    # symplectic reflection = -I on z basis pairs in D
    d=a-r;u=v+r;w=v+a
    f=lambda t:sum(count(2*d,2*t-2*k,2*z)[0] for k in range(u+1))
    h=[f(t)for t in range(w+2)]
    assert h[a]-(h[a-1] if a else 0)==int(r==0)
    assert h[v]-h[v+1]==int(r==0)
    assert h[u]-h[u+1]==1
    assert h[-1]==0
    assert max(t for t in range(a+1)if h[t]>(h[t-1]if t else 0))==d

if __name__=='__main__':
    even=sp=0
    for a in range(9):
        for v in range(max(a+1,5),15):
            for r in range(a+1):
                for z in range(a-r+1):
                    for mode in ('SO','O','det'):
                        sample(a,v,r,z,mode);even+=1
                    odd(a,v,r,z);sp+=1
    print('orthogonal',even,'symplectic',sp)
    for a,v,r in ((4,6,0),(4,6,2),(4,6,4),(5,6,0)):
        h=sample(a,v,r,(a-r)//2,'det')
        print('a,v,r',a,v,r,'F',h,'drop',h[a]-h[a-1])
