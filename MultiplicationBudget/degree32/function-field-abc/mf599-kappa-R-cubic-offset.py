#!/usr/bin/env python3
"""Exact decoupling of early I',J' in the pure-kappa high equations."""
from pathlib import Path
src=Path(__file__).resolve().with_name("mf597-kappa-R-square-offset.py")
exec(compile(src.read_text(),str(src),"exec"))

for n in (17,18,15,19,23):
    hs=[]
    for ex,c in Poly(raw[n],*Vs).terms():
        ls,kk,pp,ka,vv,xx,ii,jj,qq,rr,ww=ex
        if not ii+jj: continue
        assert n in (17,18,15) and qq and not ww,(n,ex,c)
        if n==17: assert jj,(ex,c)
        hs.append(ex)
    assert len(hs)>0 if n in (17,18,15) else len(hs)==0
    print("high",n,"offset terms, all divisible by q:",len(hs))

counts=[0]*4
for ex,c in Poly(f.subs(q,0),*Vs).terms():
    ls,kk,pp,ka,vv,xx,ii,jj,qq,rr,ww=ex
    assert not ww
    # H19/H23 do not use offsets; in the low residual a single
    # transverse variable can only be P,K,lambda, never an offset or V'.
    if pp+ka+vv+xx+ii+jj==1:
        assert pp+ka+xx==1,(ex,c)
    if not ii+jj: continue
    tv=pp+ka+vv+xx
    if not tv:
        assert ii==jj==1 and not (ls+kk+rr) and c==2,(ex,c)
        counts[0]+=1
    elif tv>=2: counts[1]+=1
    elif ii+jj>=2: counts[2]+=1
    else:
        assert ls+kk+rr,(ex,c)
        counts[3]+=1
assert counts[0]==1 and sum(counts[1:])>0
print("low offset supports (IJ, offset*transverse², offset²*transverse, offset*transverse*early):",counts)
atwall=0
for ex,c in Poly(f.subs(q,0),*Vs).terms():
    ls,kk,pp,ka,vv,xx,ii,jj,qq,rr,ww=ex
    if rr==1 and ls+kk==1 and pp+ka==1 and sum(ex)==3:
        atwall+=c*prod(v**e for v,e in zip(Vs,ex))
assert expand(atwall.subs(res0)-Rr*expected[19])==0
print("at the cubic-offset wall the q forcing term is R times the high19 jet")
print("MF25_KAPPA_R_CUBIC_OFFSET_599_OK")
