#!/usr/bin/env python3
"""Exact untruncated R-H19 cancellation and tilt-sensitive J' support."""
from pathlib import Path
src=Path(__file__).resolve().with_name("mf599-kappa-R-cubic-offset.py")
exec(compile(src.read_text(),str(src),"exec"))

new=expand(f-Rr*raw[19])
assert not new.has(W)
assert expand(new.subs({Pp:0,K:0,X:0,q:0})-2*I*J)==0
assert expand(new.diff(q).subs(z0)-f.diff(q).subs(z0))==0
hist=[0]*6
for ex,c in Poly(new.subs(q,0),*Vs).terms():
    ls,kk,pp,ka,vv,xx,ii,jj,qq,rr,ww=ex
    early=ls+kk+rr
    tv=pp+ka+vv+xx
    if not ii+jj:
        if tv==1:
            assert xx==1 and ls+kk==3 and rr==0,(ex,c)
            hist[0]+=1
        else:
            assert tv>=2,(ex,c)
            hist[1]+=1
    elif not tv:
        assert ii==jj==1 and not early and c==2,(ex,c)
        hist[2]+=1
    elif tv>=2:
        hist[3]+=1
    elif jj:
        assert ii+jj>=2 or early>=1,(ex,c)
        hist[4]+=1
    else:
        assert ii==1 and xx==1 and early>=1,(ex,c)
        hist[5]+=1
assert hist[0]==4 and hist[2]==1
print("exact new residual term types:",hist)

hist=[0]*5
l9=low[9]
assert not l9.has(q,W)
assert expand(l9.subs({Pp:0,K:0,X:0,J:0}))==0
assert expand(l9.diff(J).subs(z0))==2*Bb
for ex,c in Poly(l9.subs(J,0),*Vs).terms():
    ls,kk,pp,ka,vv,xx,ii,jj,qq,rr,ww=ex
    tv=pp+ka+vv+xx
    if tv>=2: hist[0]+=1
    elif ii:
        assert ii>=2 and tv==xx==1,(ex,c)
        hist[1]+=1
    elif xx and ls+kk+rr:
        hist[2]+=1
    else:
        assert tv==1 and rr>=2,(ex,c)
        hist[3]+=1
assert sum(hist)>0 and all(hist[j] for j in range(4))
print("low9 non-J' support with exact early freezes:",hist[:4])
print("MF25_PURE_KAPPA_EXACT_R_H19_TILTED_OFFSET_600_OK")
