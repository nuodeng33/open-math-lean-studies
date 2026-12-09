"""Linear and cubic low remainder deformation on the strong-q ridge."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-ridge-d7.py').read_text())
xx,pp,rr,bb,aa,ll,ii,zz=symbols('x pp rr bb aa ll ii zz')
Dy=Poly(xx**12+pp*xx**8+rr*xx**4+bb,xx)
Ey=Poly(aa*xx**10+ll*xx**6+ii*xx**2,xx)
Qy,Ry=divmod(Poly(xx**32,xx),Dy)
L2=(-Ey*Qy).rem(Dy)
L6=expand(L2.nth(6)+2*aa*Ry.nth(8)); L10=expand(L2.nth(10))
u6=L6.coeff(ii); u10=L10.coeff(ii)
L=expand(u6*L10.coeff(ll)-u10*L6.coeff(ll))
A=expand(u6*L10.coeff(aa)-u10*L6.coeff(aa))
assert expand(L-(12*bb**2*pp**2+12*bb**2*rr-8*bb*pp**3*rr-24*bb*pp*rr**2+pp**8-4*pp**6*rr+6*pp**4*rr**2+9*rr**4))==0
assert expand(A.subs(pp,0)-16*bb*rr**3)==0
spec={pp:0,rr:-3*zz**2,bb:-Q(9,2)*zz**3,aa:0,ii:-3*zz*ll}
D0=Poly(Dy.as_expr().subs(spec),xx)
E0=Poly(Ey.as_expr().subs(spec),xx)
Qz=Poly(xx**32,xx).quo(D0)
for ord0 in range(1,4):
    Qz,Rz=divmod(-E0*Qz,D0)
D3=expand(u6.subs(spec)*Rz.nth(10)-u10.subs(spec)*Rz.nth(6))
assert expand(D3+594*ll**3*zz**5)==0
assert expand(A.subs(spec)-1944*zz**9)==0
print('231: exact low even deformation has a crossover at e=2/11, with cubic coefficient -594*z^5.')
