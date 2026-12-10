#!/usr/bin/env python3
"""Exact corrected low5 near the early-R pure-kappa baseline."""
from pathlib import Path
src=Path(__file__).resolve().with_name("mf600-kappa-exact-R-high19-tilted-offset.py")
exec(compile(src.read_text(),str(src),"exec"))

out=0
re=Yrem.get((5,),R.zero)+(2*hr-y3)*Yrem.get((8,),R.zero)
for (i,j,*dr,bb,u,z,f0),c in re.items():
    assert j>=1 and (j-1)%2==0
    iy=(j-1)//2
    ix=i+iy
    assert ix>=0 and ix%2==0
    cu=Rational(str(c))*X**(ix//2)*S**iy*Bb**bb*F2**u*F3**z*F5**f0
    out+=cu*prod(v**p for v,p in zip((L,K,I+(3-F2)*Rr,J+(3-F3)*Rr,V+bas,Pp,Rr),dr))
assert not out.has(q,W)
core=expand(out.subs({Pp:0,K:0,V:0,X:0}))
assert expand(core.subs({I:0,J:0})-Rr**3*(3*F3-8))==0
assert expand(core.diff(I).subs({I:0,J:0}))==0
assert expand(core.diff(J).subs({I:0,J:0})+3*Rr**2)==0
print("corrected low5 pure baseline R^3(3F3-8); its only linear offset -3R^2 J'")
print("MF25_PURE_KAPPA_EARLY_R_LOW5_OBSTRUCTION_602_OK")
