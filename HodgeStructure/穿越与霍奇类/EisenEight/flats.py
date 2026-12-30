"""Integral incidence for E8 with a fixed-point-free order-three element."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd
import sys
if not __debug__:raise SystemExit("Run without -O")
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"GaussianSeven"))
from roots import roots,ref,dot,a2pairs

R=sorted(roots())
pos={a:j for j,a in enumerate(R)}
def perm(f,twist=0):
    return bytes([pos[f(a)] for a in R]+[240+(j+twist)%3 for j in range(3)]+list(range(243,256)))
def rotation(x):
    for a,b in aa:
        x=ref(ref(x,b),a)
    return x
aa=a2pairs()
B=perm(rotation,2)
one=bytes(range(256))
def prod(a,b):
    return b.translate(a)
def inv(a):
    v=bytearray(256)
    for j,k in enumerate(a):v[k]=j
    return bytes(v)

reflections=[perm(lambda a:ref(a,b))for b in R]
assert prod(prod(B,B),B)==one
assert all(all(x+y+z==0 for x,y,z in zip(a,R[B[j]],R[B[B[j]]]))for j,a in enumerate(R))

def primitive(a):
    g=gcd(*a)
    if not g:return None
    if next(t for t in a if t)<0:g=-g
    return tuple(t//g for t in a)
def cancel(a,b,j):
    if not a[j]:return a
    return primitive([b[j]*x-a[j]*y for x,y in zip(a,b)])
def extend(basis,v):
    v=primitive(v)
    for j,u in basis:
        if v is None:return basis
        v=cancel(v,u,j)
    if v is None:return basis
    j=next(i for i,x in enumerate(v) if x)
    out=[(i,cancel(u,v,j))for i,u in basis]
    return tuple(sorted(out+[(j,v)]))
def step(basis,j):
    return extend(extend(basis,R[j]),R[B[j]])
def mask(basis):
    return frozenset(j for j in range(240) if step(basis,j)==basis)
def orbit(seeds,generators):
    v=list(seeds);s=set(v)
    for x in v:
        for a in generators:
            y=frozenset(a[j] for j in x)
            if y not in s:v.append(y);s.add(y)
    return s

def arrange():
    oneDim={}
    for j in range(240):
        line=step((),j)
        assert len(line)==2
        if line not in oneDim:oneDim[line]=j
    assert len(oneDim)==40
    reps=list(oneDim.values())
    generators=[prod(reflections[j],reflections[B[j]])for j in reps]
    assert all(prod(a,B)==prod(B,a)for a in generators)
    layers=[{()},set(oneDim)]
    for h in [2,3,4]:
        layers.append({y for x in layers[-1]for j in reps if len(y:=step(x,j))==2*h})
    masks=[{mask(x) for x in layer} for layer in layers]
    assert all(len(a)==len(b)for a,b in zip(layers,masks))
    print("flat counts by codimension",[len(a)for a in masks],flush=True)
    seen={}
    result=[]
    for h in reversed(range(5)):
        remain=masks[h].copy()
        while remain:
            seed=min(remain,key=lambda a:sorted(a))
            cyc=orbit([seed],generators)
            assert cyc<=remain
            remain-=cyc
            mu={1 if h==4 else -sum(v for y,v in seen.items()if x<y)for x in cyc}
            assert len(mu)==1
            u=mu.pop()
            seen.update({a:u for a in cyc})
            print("dim",4-h,"roots",len(seed),"orbit",len(cyc),"mu",u,flush=True)
            if 0<h<4:result.append((4-h,len(seed),len(cyc),u,sorted(seed)))
    return result
if __name__=="__main__":
    arrange()
