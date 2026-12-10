#!/usr/bin/env python3
"""Audit every potentially early single late-freeze contribution."""
from pathlib import Path
from sympy import Poly, Rational, expand, symbols, prod, factor
p=Path(__file__).resolve().parent
s=(p/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])
A,Yh,L,K,I,J,V,W,Pp,Rr,Bb,X,S,F2,F3,F5,Fu=symbols('aa hh LL KK II JJ VV WW PP RR BB XX SS F2 F3 F5 Fu')
Vs=(L,S,Pp,K,V,X,I,J,q,Rr,W)
bas=(3-F3)*L+(3*F3-4)*S/2
Ds={d[2]:A,d[3]:Yh,d[4]:Pp,d[6]:A*L,d[7]:Yh*K,d[8]:Rr,
    d[9]:A*Yh*(V+bas),d[10]:A*(I+(3-F2)*Rr),d[11]:Yh*(J+(3-F3)*Rr),d[12]:Bb}
for jj in (4,6,7,9):
 ff={0:1,1:A*Yh,2:A,3:Yh}[jj%4]
 frozen={Y[i]:{2:A*F2,3:Yh*F3,5:A*Yh*F5,jj:ff*Fu}.get(i,0) for i in range(2,13)}
 for n,(u,v) in [(17,(0,1)),(18,(1,0)),(15,(1,1))]:
    H1=H[n].subs(d[5],D7exact).subs(Ds).subs(frozen).subs(t,0)
    P=Poly(H1,A,Yh,Fu)
    r=Rational(0)
    for (i,j,f),c in P.terms():
        if f!=1:continue
        assert j>=v and (j-v)%2==0
        iy=(j-v)//2;i0=i-u+iy
        assert i0>=0 and i0%2==0
        r+=c*X**(i0//2)*S**iy
    pol=Poly(r,*Vs)
    near=[(sum(ex),ex) for ex,c in pol.terms() if c]
    pure=expand(r.subs({q:0,V:0,I:0,J:0,Pp:0,K:0,X:0,Rr:0,W:0}))
    lin=sum(c*prod(x**a for x,a in zip(Vs,ex)) for ex,c in pol.terms() if sum(ex)==1)
    assert all(e>=2 for e,ex in near),(jj,n,near)
    if jj==4: assert pure==0,(n,pure)
    print(jj,n,"non-t freeze: degree >=2", "no pure L,kappa" if jj==4 else "checked",flush=True)
print("MF25_PURE_KAPPA_LATE_FREEZE_QUADRATIC_SUPPORT_604_OK")

# At the origin in the principal variables, the exact F4 term in low11
# equals b times the corresponding high23 term. Neither term is zero.
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
fz={Y[i]:{2:A*F2,3:Yh*F3,4:Fu,5:A*Yh*F5}.get(i,0) for i in range(2,13)}
at_origin={d[i]:{2:A,3:Yh,12:Bb}.get(i,0) for i in range(2,13) if i!=5}
hh23=Poly(H[23].subs(d[5],D7exact).subs(at_origin).subs(fz).subs({t:0,q:0}),A,Yh,Fu)
hi=hh23.coeff_monomial(A*Yh*Fu)
E,*es=ring('aa,hh,bb,f2,f3,f5',QQ)
a0,h0,b0,f2,f3,f5=es
Px,xx=ring('x',E)
d5h=a0*h0*(f5-6+3*f2+3*f3-2*f2*f3)/3
div=xx**12+a0*xx**10+h0*xx**9+d5h*xx**7+b0
rlow=(xx**28).rem(div).get((11,),E.zero)
lo=0
for (a,h,b,u,v,w),c in rlow.items():
    assert h>=1 and (h-1)%2==0 and (a-1+(h-1)//2)%2==0
    if (a,h)==(1,1):
        lo+=Rational(str(c))*Bb**b*F2**u*F3**v*F5**w
assert hi!=0 and expand(lo-Bb*hi)==0
print("pure linear F4 in low11 exactly equals b times the high23 contribution")
print("MF25_PURE_KAPPA_F4_LOW_Q_CANCELLATION_604_OK")
