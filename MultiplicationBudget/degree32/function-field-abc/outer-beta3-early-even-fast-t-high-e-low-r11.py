"""Original R11 frozen residual in the high-e faster-t chart."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-critical-tie-low-gcd.py').read_text())
for j0 in range(1,uT.degree()+1):
    if j0==1:
        assert expand(uT.nth(j0)-Q(3,8)*(-3*d[2]**2+2*d[2]*Y[2]+2*d[4]-Y[4]))==0
    else:
        lower(uT.nth(j0),ends_0)
strict_endpoints(V.nth(0)-2*d[4]*delta,Q(2,3),2,lambda yy:5)
strict_endpoints(V.nth(1)+Q(3,4)*d[6]+Q(31,2)*d[2]*d[4],Q(2,3),2,lambda yy:yy)
Xh,Rh,Aa,Ff,Uu=symbols('xh Rh Aa Ff Uu')
def Hpoly(expr):
    return Poly(expr,Xh)
Dh=Hpoly(Xh**12+Rh*Xh**4)
De=(7*Aa*Uu-8*Ff)/12
Qe=Hpoly(Xh**32).quo(Dh)
E1=Hpoly(Xh**10+Rh*Xh**2/3)
H0=Hpoly(Uu*(3*Xh**9+Rh*Xh)/8)
H1=Hpoly(De*(Xh**9+Rh*Xh/3)/80)
T5=Hpoly(-Q(21,40)*De*Xh**7)
QE=(-E1*Qe).quo(Dh)
QH1=(-H1*Qe).quo(Dh)
QA=Hpoly(Aa*Xh**30).quo(Dh)
RR=(Hpoly(Ff*Xh**27)-E1*QH1-H1*QE-H0*QA-T5*Qe).rem(Dh)
assert expand(RR.nth(11)-Q(8,45)*Rh**2*De)==0
print('234: the original R11 frozen residue equals 8*r²*Delta/45 on the high-e faster-t cone.')
