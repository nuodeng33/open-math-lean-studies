"""Centralizer of an order-three E8 rotation on a four-dimensional eigenblock."""
from pathlib import Path
import sys,json
from collections import Counter
from flats import one,B,prod,R,inv,reflections,arrange,dot,pos
from math import gcd

def local_spectrum(x):
    powers=[];u=one
    while True:
        q=sum(dot(a,R[u[j]])for j,a in enumerate(R))
        assert q%240==0
        powers.append(q//240)
        u=prod(x,u)
        if u[:240]==one[:240]:break
    m=len(powers)
    out=[0]*m
    ranks={}
    for d in range(1,m+1):
        if m%d:continue
        h,r=divmod(sum(powers[::d]),m//d)
        assert not r
        ranks[d]=h-sum(v for n,v in ranks.items()if d%n==0)
        hit=[j for j in range(m)if m//gcd(m,j)==d]
        val,r=divmod(ranks[d],len(hit))
        assert not r and val>=0
        for j in hit:out[j]=val
    assert sum(out)==8
    return out
if not __debug__:raise SystemExit("Run without -O")

def mark(x):
    return x[:240]+bytes([241,242,240])+x[243:]
def generate(gs):
    table=[one];seen={one}
    for x in table:
        for a in gs:
            y=prod(x,a)
            if y not in seen:table.append(y);seen.add(y)
    return table,seen
def subgroup(info):
    dim,nroots,orb,mob,labels=info
    gens=[];table,seen=generate([])
    allpos={mark(prod(reflections[i],reflections[B[i]]))for i in labels}
    allneg={inv(x)for x in allpos}
    assert len(allpos)*6==nroots and not allneg.intersection(allpos)
    for x in sorted(allpos):
        assert prod(B,x)==prod(x,B)
        if x not in seen:
            gens.append(x)
            table,seen=generate(gens)
    ginv=[inv(a)for a in gens]
    assert len(table)=={240:155520,72:648,30:72,24:24,12:9,6:3}[nroots]
    assert len({x[:240]for x in seen})==len(table)
    if nroots==240:
        assert len({x[0] for x in seen})==240
        assert any(all(x[j]==pos[tuple(-c for c in v)] for j,v in enumerate(R)) for x in seen)
        assert all(sum(x[j]==j for j in range(240))==72 for x in allpos|allneg)
        print("transitive on 240 roots, central -I and 72 fixed roots verified",flush=True)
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
    raw=[local_spectrum(x)for x in rep]

    spec=raw
    inverse=[lab[inv(x)]for x in rep]
    assert all(spec[i]==s for i,s in zip(inverse,spec))
    Rs=[i for i,x in enumerate(rep)if x in allpos]
    Bs=[i for i,x in enumerate(rep)if x in allneg]
    assert all(phase[i]==1 for i in Rs)
    assert all(phase[i]==2 for i in Bs)
    assert set(Rs)=={lab[x] for x in allpos}
    assert set(Bs)=={lab[x] for x in allneg}
    assert sum(sizes[j] for j in Rs)==nroots//6
    assert sum(sizes[j] for j in Bs)==nroots//6
    print("roots",nroots,"order",len(table),"classes",len(rep),
          "R sizes",[sizes[i]for i in Rs],"conjugate sizes",[sizes[i]for i in Bs],flush=True)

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
                phase=phase,raw=raw,spectra=spec,inverse=inverse,
                R=Rs,B=Bs,mult=mult)


if __name__=="__main__":
    dat=[subgroup(f)for f in [(0,240,1,1,list(range(240)))]+arrange()]
    assert all(len({i for i,s in enumerate(t['spectra'])if 8-s[0]==2}^set(t['R']+t['B']))==0 for t in dat)
    blob=json.dumps(dat,separators=(',',':')).encode()+b'\n'
    output=Path("classes.json")
    if output.exists():assert blob==output.read_bytes()
    else:output.write_bytes(blob)
