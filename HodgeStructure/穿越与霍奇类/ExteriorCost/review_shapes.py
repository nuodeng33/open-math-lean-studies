"""Regenerate compressed hard/soft cases with unordered supports.
Use a proposed shift from the old integer search, but recompute the formal
nonzero conditions as pairs of coefficients rather than encoded integers.
"""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'OddSlice'))
from soft_cert import gen
from anchored import patterns,witness
H=1009

def hard(b,c):
    for k in range(1,10):
        T=k+1
        atoms=[(v,(0,T)) for v in {b,c}]
        for i in range(1,T):
            atoms.extend([(b,(0,i)),(c,(i,T))])
            if b==c:atoms.append((b,(0,i,T)))
        for m in range(1,5):
            for E in combinations_with_replacement(atoms,m):
                if not any(v==len(ids) for v,ids in E):continue
                # Each intersection consumes copies of one label on all its items.
                counts=Counter((i,v) for v,ids in E for i in ids)
                if any(s > 1+int((i==0 and v==b) or (i==T and v==c)) for (i,v),s in counts.items()):continue
                direct=sorted(v for v,ids in E if 0 in ids and T in ids)
                if len(direct)>2 or (len(direct)==2 and direct!=sorted([b,c])):continue
                active={i for i,v in counts if 1<=i<T}
                if any(i not in active and i+1 not in active for i in range(1,k)):continue
                yield (k,tuple(sorted(E)))
def soft(c,tf):
    # Encode ordinary gap lengths by bits and then place marked inner edges.
    for p in range(3):
        if p+int(tf)>2:continue
        for gaps in product((0,1),repeat=p+1):
            b=p+sum(gaps)
            if not b:continue
            ordids=[j+sum(gaps[:j+1]) for j in range(p)]
            # F has a interior nodes. Generate marks as lengths of the two flanks.
            if not tf:fvals=[(i,None) for i in (0,1)]
            elif c==1:fvals=[(i+j,(i,i+1)) for i,j in product((0,1),repeat=2)]
            else:
                fvals=[(i,(end,)) for i in (0,1) for end in (0,i+1)]
                fvals+=[(i+j+1,(i+1,)) for i,j in product((0,1),repeat=2)]
            for a,w in fvals:
                for e in [(0,a+1),(0,),(a+1,)]:
                    yield a,b,c,e,w,tuple((a+2+j,) for j in ordids)
def line(z):
    return (1,0) if z==H else (0,z)
def add(*v):return tuple(map(sum,zip(*v)))
def neg(v):return (-v[0],-v[1])
def encoded(v):return H*v[0]+v[1]
def verify(l,s,special=False):
    u,x,_=witness(l,s)
    assert len(l)==len(u)
    dl=[];nz=[]
    for i,(z,r) in enumerate(zip(l,u)):
        at=Counter(v for v,J in s if i in J)
        assert r==0 or at[r]==1+int(z==r)
        dl.extend([line(r),add(line(z),neg(line(r))),neg(line(z))])
    for z,J in s:
        c=line(z)
        y=add(c,*(neg(line(u[i])) for i in J))
        nz.append(y)
        dl.extend([y]+[add(line(u[i]),neg(c)) for i in J]+[c]*(len(J)-1))
    C=Counter(dl)
    surplus=[a for a in C if C[a]>C.get(neg(a),0)]
    pivots=[a for a in surplus if encoded(a)==x]
    assert len(pivots)==1
    x,=pivots
    nz.append(x)
    nz.extend(add(x,y) for y in surplus)
    roots=set()
    for m,b in nz:
        if m==0:assert 0<abs(b)<11
        else:
            assert not special and 0<abs(m)<11
            t=Fraction(-b,m)
            if t not in (0,1,2):roots.add(t)
    for r in roots:
        assert r in (-1,3,4)
        f=lambda z:int(r) if z==H else z
        verify([f(t) for t in l],[(f(z),J) for z,J in s],True)
    return roots
def check():
    stats=Counter()
    for b,c in ((2,2),(3,3),(2,H)):
        allp=set(hard(b,c))
        pg={(k,tuple(sorted(E))) for k,E in patterns(b,c)}
        assert pg==allp,(pg-allp,allp-pg)
        for k,e in pg:
            if c==2 and k==1 and e==((2,(0,2)),):continue
            rr=verify([b]+[1]*k+[c],[(1,(i,i+1)) for i in range(k+1)]+list(e))
            stats['hard']+=1
            stats['hard_spec']+=len(rr)
    for c,tf in product([1,H],[False,True]):
        pg=list(gen(c,tf))
        crit=set(soft(c,tf))
        gh={p for *_,p in pg}
        assert gh==crit,(gh-crit,crit-gh)
        for ls,sh,(a,b,c,e,w,t) in pg:
            if not w and not t and c==1:continue
            rr=verify(ls,sh)
            stats['soft']+=1
            stats['soft_spec']+=len(rr)
    print(dict(stats))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    check()
