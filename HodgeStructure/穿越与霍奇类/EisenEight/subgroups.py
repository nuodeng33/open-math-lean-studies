"""All proper pointwise stabilizers, via 240 roots plus a scalar residue."""
from flats import *
from math import prod as product_of,lcm
from inputs import weights
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import json

def mu(n):
    p=2;t=1
    while p*p<=n:
        if n%p==0:
            n//=p;t=-t
            if n%p==0:return 0
        p+=1
    return -t if n>1 else t
def realtrace(v,k):
    n=len(v)
    return sum(v[(n//d)%n]*sum(j*mu(d//j)for j in range(1,d+1)if d%j==k%j==0)
               for d in range(1,n+1)if n%d==0)
def traces(v):
    return tuple(realtrace(v,k)for k in range(1,9))

def spectral(table):
    rv=[v for v,pair in zip(table["spectra"],table["characters"][2])if pair==[1,0]]
    lookup={traces(v):v for v in rv}
    assert len(lookup)==len(set(map(tuple,rv)))
    return lookup
def local_spectrum(x,lookup):
    y=one;tx=[]
    for k in range(8):
        y=prod(y,x)
        s=sum(dot(a,R[y[j]])for j,a in enumerate(R))
        assert s%240==0
        tx.append(s//240)
    return lookup[tuple(tx)]
def twist(v,sg):
    m=len(v);n=lcm(m,3)
    out=[0]*n
    for j,a in enumerate(v):out[(j*(n//m)+sg*(n//3))%n]+=a
    g=gcd(n,*(j for j,a in enumerate(out)if a))
    return out[::g]
def simple(labels):
    P={R[j]for j in labels if next(x for x in R[j] if x)>0}
    return [pos[x]for x in sorted(P) if not any(tuple(a-b for a,b in zip(x,y))in P for y in P)]
def subgroup(info,lookup):
    dim,nroots,orb,mob,labels=info
    rr=simple(labels)
    assert len(rr)==8-2*dim
    gens=[B]+[reflections[j] for j in rr]
    ginv=[inv(a)for a in gens]
    table=[one];seen={one}
    for x in table:
        for a in gens:
            y=prod(x,a)
            if y not in seen:table.append(y);seen.add(y)
    assert all(reflections[j] in seen for j in labels)
    assert all(x[240]>=240 for x in seen)
    assert len(table)=={72:155520,30:3456,24:576,12:108,6:18}[nroots]
    del seen
    lab={};rep=[];sizes=[]
    for x in table:
        if x in lab:continue
        j=len(rep)
        U=[x];lab[x]=j
        for y in U:
            for a,b in zip(gens,ginv):
                t=prod(a,prod(y,b))
                if t not in lab:
                    U.append(t);lab[t]=j
        rep.append(x);sizes.append(len(U))
    assert len(lab)==len(table)==sum(sizes)
    phase=[x[240]-240 for x in rep]
    raw=[local_spectrum(x,lookup)for x in rep]
    spec=[twist(s,p)for s,p in zip(raw,phase)]
    inverse=[lab[inv(x)]for x in rep]
    assert all(spec[i]==[s[0]]+s[:0:-1] for i,s in zip(inverse,spec))
    root=lab[B]
    central=len(table)//sizes[root]
    Rs=[i for i,r in enumerate(raw) if r==[7,1]and not phase[i]]
    Bs=[i for i,r in enumerate(raw) if r==[0,4,4]and phase[i]==2]
    assert root in Bs
    assert sum(sizes[j]for j in Rs)==nroots//2
    print("roots",nroots,"order",len(table),"classes",len(rep),"central",central,
          "R sizes",[sizes[i]for i in Rs],"B sizes",[sizes[i]for i in Bs],flush=True)
    # For z in class k and h in class j, (zh)h^-1=z.
    mult=[]
    for k,z in enumerate(rep):
        pairs=Counter((lab[prod(z,h)],inverse[lab[h]])for h in table)
        for (i,j),v in pairs.items():
            assert v==pairs[j,i] and (phase[i]+phase[j])%3==phase[k]
            mult.append([i,j,k,v])
    degrees=Counter()
    for i,j,k,v in mult:degrees[i,j]+=sizes[k]*v
    assert all(degrees[i,j]==a*b for i,a in enumerate(sizes) for j,b in enumerate(sizes))
    return dict(dim=dim,roots=nroots,orbit=orb,mu=mob,order=len(table),sizes=sizes,
                phase=phase,raw=raw,spectra=spec,inverse=inverse,root=root,
                R=Rs,B=Bs,mult=mult)

if __name__=="__main__":
    from inputs import read
    lookup=spectral(read()["E8"])
    dat=[subgroup(f,lookup)for f in arrange()]
    Path("flatinputs.json").write_bytes(json.dumps(dat,separators=(',',':')).encode()+b'\n')
