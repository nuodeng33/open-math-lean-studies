#!/usr/bin/env python3
"""Exact full-range late-freeze support for the two same-leading charts."""
from sympy import symbols,Poly,Rational,expand,prod,factor
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
R,*Zz=ring('aa,hh,LL,KK,II,JJ,VV,PP,RR,BB,F2,F3,F5',QQ)
ar,hr,lr,kr,ir,jr,vr,pr,rr,br,f2,f3,f5=Zz
Pc,Xr=ring('x',R)
Y= symbols('LL KK II JJ VV PP RR BB F2 F3 F5')
ll,kk,ii,jj,vv,pp,Rr,Bb,F2,F3,F5=Y
lam,kap=symbols('XX SS')
y2,y3,y5=ar*f2,hr*f3,ar*hr*f5
d5=(y5-6*ar*hr+3*hr*y2+3*ar*y3-2*y2*y3)/3
c5=6*ar*hr-2*ar*y3-2*hr*y2-2*d5+y5
DR=Xr**12+ar*Xr**10+hr*Xr**9+pr*Xr**8+d5*Xr**7+ar*lr*Xr**6+hr*kr*Xr**5+rr*Xr**4+ar*hr*vr*Xr**3+ar*ir*Xr**2+hr*jr*Xr+br
small={4,6,7,9}
for t in (4,6,7,8,9,10,11):
 sc={0:R.one,1:ar*hr,2:ar,3:hr}[t%4]
 rem=(sc*Xr**(32-t)).rem(DR)
 for n,(u0,v0),co in [(5,(0,1),2*hr-y3),(6,(1,0),2*ar-y2),(11,(1,1),0),(7,(1,1),0),(3,(1,1),-c5),(9,(0,1),0),(10,(1,0),0)]:
    out=Rational(0)
    z=rem.get((n,),R.zero)+co*rem.get((8,),R.zero)
    for (i,j,*dr,b,u,v,w),c in z.items():
        assert j>=v0 and (j-v0)%2==0
        iy=(j-v0)//2;ix=i-u0+iy
        assert ix>=0 and ix%2==0
        if ix//2+iy+sum(dr)>1:continue
        cu=Rational(str(c))*lam**(ix//2)*kap**iy*Bb**b*F2**u*F3**v*F5**w
        out+=cu*prod(x**k for x,k in zip(Y,dr))
    frozen_zero={ll:0,kk:0,ii:0,jj:0,vv:0,pp:0,Rr:0,lam:0,kap:0}
    if n in (5,6,3):
        assert expand(out.subs(frozen_zero))==0,(t,n,out)
        if t in small:
            assert expand(out.subs({ii:0,jj:0,Rr:0}))==0,(t,n,out)
    if n in (7,9,10) and t in small:
        assert expand(out.subs(frozen_zero))==0,(t,n,out)
    print(t,n,'checked corrected low constant and linear',factor(out),flush=True)
print("MF25_SIMULTANEOUS_LATE_LOW_SUPPORT_618_OK")
