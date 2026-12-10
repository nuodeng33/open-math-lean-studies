#!/usr/bin/env python3
"""Exact first jet of the first late frozen coefficient."""
from pathlib import Path
from sympy import Poly, Rational, expand, symbols, prod, factor
p=Path(__file__).resolve().parent
s=(p/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,Yh,L,K,I,J,V,W,Pp,Rr,Bb,X,S,F2,F3,F4,F5=symbols('aa hh LL KK II JJ VV WW PP RR BB XX SS F2 F3 F4 F5')
Vs=(L,S,Pp,K,V,X,I,J,q,Rr,W)
bas=(3-F3)*L+(3*F3-4)*S/2
frozen={Y[i]:{2:A*F2,3:Yh*F3,4:F4,5:A*Yh*F5}.get(i,0) for i in range(2,13)}
Ds={d[2]:A,d[3]:Yh,d[4]:Pp,d[6]:A*L,d[7]:Yh*K,d[8]:Rr,
    d[9]:A*Yh*(V+bas),d[10]:A*(I+(3-F2)*Rr),d[11]:Yh*(J+(3-F3)*Rr),d[12]:Bb}
for n,(u,v) in [(17,(0,1)),(18,(1,0)),(15,(1,1))]:
    h=H[n].subs(d[5],D7exact).subs(Ds).subs(frozen).subs(t,W)
    P=Poly(h,A,Yh,F4)
    r=0
    for (i,j,f),c in P.terms():
        if f!=1:continue
        assert j>=v and (j-v)%2==0
        iy=(j-v)//2;i0=i-u+iy
        assert i0>=0 and i0%2==0
        r+=c*X**(i0//2)*S**iy
    pol=Poly(r,*Vs)
    jet=expand(sum(c*prod(x**a for x,a in zip(Vs,ex)) for ex,c in pol.terms() if sum(ex)<=1))
    expect={17:W*(2*F3-3),18:W*(2*F2-3),15:-W*(2*F2+2*F3-F5-6)}[n]
    assert expand(jet-expect)==0,(n,jet)
    print(n,"exact normalized linear F4 contribution:",jet,flush=True)
print("MF25_PURE_KAPPA_FROZEN_CUTOFF_TWO_603_OK")
