"""Dimension checks in the three sevenfold covers, from branch counts."""
from itertools import product
from math import comb

ROWS = [(4,11,3,0,0,0),(0,0,8,0,7,3),(1,0,0,11,4,2)]
G = [pow(3,i,7) for i in range(6)]
Q = list(product((-1,0,1), repeat=3))
N = 145

def score(row, b):
    t = sum(u*(7-2*(a*b%7)) for a,u in enumerate(row,1))
    assert t%7==0
    return t//7

def axes(row, v):
    return tuple(sum(v[i]*score(row, G[(i+j)%6]) for i in range(3)) for j in range(6))

def simple(v):
    return sum((-1)**i*x for i,x in enumerate(v))%3

def counts(z):
    v = [1]
    for _ in range(z):
        w = [0]*(len(v)+16)
        for i,n in enumerate(v):
            for j in range(17):
                w[i+j]+=n
        v=w
    return v

def count_direct():
    sets = [{v:axes(row,v) for v in Q} for row in ROWS]
    h,generated,direct = [0]*N,[0]*N,[0]*N
    feasible = []
    for t in product(Q, repeat=3):
        if any(sum(col) for col in zip(*(a[v] for a,v in zip(sets,t)))):
            continue
        feasible.append(t)
        # Equal labels are checked after the six Hodge sums, not assumed.
        assert t[0]==t[1]==t[2]
        filled = sum(abs(x) for v in t for x in v)
        offset=8*filled
        for j,n in enumerate(counts(9-filled),offset):
            h[j]+=n
            if simple(t[2])==0: generated[j]+=n
            if not filled: direct[j]+=n
    assert len(feasible)==27
    return h,generated,direct

def bounded(r,k):
    # Independent inclusion-exclusion for coefficients of (1+x+...+x^16)^r.
    if k<0:return 0
    if r==0:return int(k==0)
    return sum((-1)**i * comb(r,i)*comb(k-17*i+r-1,r-1)
               for i in range(min(k//17,r)+1))

def check():
    if not __debug__: raise RuntimeError("Run with checks enabled")
    h,g,s=count_direct()
    assert h==h[::-1] and g==g[::-1] and s==s[::-1]
    for j in range(N):
        p0,p1,p2,p3=[bounded(9-3*i,j-24*i) for i in range(4)]
        assert s[j]==p0
        assert g[j]==p0+6*p2+2*p3
        assert h[j]==p0+6*p1+12*p2+8*p3
    assert h[:24]==g[:24] and h[24]-g[24]==6
    assert g[:48]==s[:48] and g[48]-s[48]==6
    assert sum(g)-sum(s)==29480
    assert sum(h)-sum(g)==144854898
    print("All 19683 choices and 145 codimensions checked.")
    print("Proper products, with repeated inputs, complete:",sum(s),sum(g),sum(h))
    print("Extra by contraction, still missing:",sum(g)-sum(s),sum(h)-sum(g))
    for i in (24,48,72,96,120):
        print(i,h[i],g[i],s[i],h[i]-g[i])
if __name__=="__main__": check()
