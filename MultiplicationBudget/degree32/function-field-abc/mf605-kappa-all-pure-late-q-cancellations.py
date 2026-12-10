#!/usr/bin/env python3
"""Exact cancellation in low11-bH23 of every single late coefficient of weight <8."""
from pathlib import Path
from sympy import Poly, Rational, expand, symbols
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
p=Path(__file__).resolve().parent
s=(p/'outer-beta3-exact-high-weights.py').read_text()
exec(s[:s.index('for n,expr in H.items():')])

aa,hh,bb,f2,f3,f5,fu=symbols('aa hh bb f2 f3 f5 fu')
Z,*z=ring('aa,hh,bb,f2,f3,f5',QQ)
A,D,B,F2,F3,F5=z
P,X=ring('x',Z)
D5=A*D*(F5-6+3*F2+3*F3-2*F2*F3)/3
Dv=X**12+A*X**10+D*X**9+D5*X**7+B
for j in (4,6,7,9):
    sc={0:1,1:aa*hh,2:aa,3:hh}[j%4]
    fz={Y[i]:{2:aa*f2,3:hh*f3,5:aa*hh*f5,j:sc*fu}.get(i,0) for i in range(2,13)}
    dvs={d[i]:{2:aa,3:hh,12:bb}.get(i,0) for i in range(2,13) if i!=5}
    hi=Poly(H[23].subs(d[5],D7exact).subs(dvs).subs(fz).subs({t:0,q:0}),aa,hh,fu)
    co=hi.coeff_monomial(aa*hh*fu)
    sc={0:Z.one,1:A*D,2:A,3:D}[j%4]
    raw=(sc*X**(32-j)).rem(Dv).get((11,),Z.zero)
    part=0
    for (a,aH,b,u,v,w),c in raw.items():
        if (a,aH)==(1,1):
            part+=Rational(str(c))*bb**b*f2**u*f3**v*f5**w
    assert expand(part-bb*co)==0,(j,part,co)
    print(j,"exact pure low11 minus b*H23 contribution zero",flush=True)
print("MF25_PURE_KAPPA_ALL_PURE_LATE_Q_CANCELLATIONS_605_OK")
