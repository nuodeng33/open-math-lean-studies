"""Integral intersections on Gr(7,21). No geometry is inferred by this check."""
from functools import lru_cache
from itertools import product
import math

def partitions(n,k,b):
    if k==0:
        if n==0: yield ()
        return
    for h in range(min(n,b),-1,-1):
        if n-h<=(k-1)*h:
            for t in partitions(n-h,k-1,h):
                yield (h,)+t

@lru_cache(None)
def terms(n,m):
    # (x-y)(x+y)^3=x^4+2x^3y-2xy^3-y^4. t is exponent of y.
    v=[(0,1),(1,2),(3,-2),(4,-1)]
    if n==0: return [((),1)] if m==0 else []
    return [((e,)+a,c*b) for e,c in v if 0<=m-e<=4*(n-1) for a,b in terms(n-1,m-e)]

def alt_sort(z):
    if len(set(z))!=len(z):return 0,z
    s=(-1)**sum(z[i]<z[j] for i in range(len(z)) for j in range(i+1,len(z)))
    return s,tuple(sorted(z,reverse=True))

@lru_cache(None)
def vand(a):
    if not a:return 1
    if a[-1]<0 or a[0]>4*(len(a)-1) or sum(a)!=2*len(a)*(len(a)-1):return 0
    n=len(a)-1
    r=0
    for t,k in terms(n,4*n-a[0]):
        s,v=alt_sort(tuple(x-y for x,y in zip(a[1:],t)))
        if s:r+=k*s*vand(v)
    return r

def degree(p):
    n=len(p)
    a=tuple(21-i-1-3-l for i,l in enumerate(reversed(p)))
    return vand(a)

def v2(x):return 999 if x==0 else (x&-x).bit_length()-1

@lru_cache(None)
def pier(a,n):
    options=[range(min(n+1,15-a[0]))]+[range(1+min(n,a[i-1]-a[i])) for i in range(1,len(a))]
    return tuple(tuple(x+y for x,y in zip(a,b)) for b in product(*options) if sum(b)==n)

@lru_cache(None)
def hs(a,b):
    if not b:return degree(a)
    return sum(hs(c,b[1:]) for c in pier(a,b[0]))

def main():
    dd=[(degree(a),a) for a in partitions(14,7,14)]
    assert all(d>=0 for d,a in dd)
    print('Gr top gcd/2^21',math.gcd(*(d for d,_ in dd)),len(dd))
    print('smallest Gr',sorted((v2(d),d,a) for d,a in dd if d)[:8])
    data=[]
    for sh in partitions(14,7,14):
        for k in range(4):
            a=sh[:k];b=sh[k:]+(0,)*k
            if a and min(a)<4:continue
            d=hs(b,a)
            if d:data.append((v2(d)+21-k,d*2**(21-k),a,b))
    print('with special OG classes',sorted(data)[:8])
    print('intersection gcd',math.gcd(*(d for _,d,_,_ in data)))
    print('stats',vand.cache_info())

if __name__=='__main__':main()
