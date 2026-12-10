from pathlib import Path
root=Path(__file__).resolve().parent
base=root/'mf579-simultaneous-quad-branch-membership.py'
s=base.read_text().split('degree2=homogeneous(Gs[15]')[0]
__file__=str(base)
exec(compile(s,str(base),'exec'))
freeze={U:0,Z:0,T:0,Bb:1,S0:0,X:1}
Nv=3*K+3*L-18*Pp+22
dA=Symbol('alpha'); rr,ww=symbols('rr ww')

col=[]
for n in [5,6,3]:
 g=expand(homogeneous(Ls[n],2).subs(freeze).subs(V,Nv).subs({I:3*rr+dA,J:3*rr-dA,Rr:rr,W:ww,q:0},simultaneous=True))
 col.append((factor(g.coeff(dA,1).subs({rr:0,ww:0})),factor(g.coeff(rr,1).subs({dA:0,ww:0}))))
assert [tuple(map(expand,r)) for r in col]==[tuple(map(expand,r)) for r in [
 (2*(2*Pp+3),-6*(K+2*Pp-3)),
 (-2*(2*Pp+1),-2*(3*L+6*Pp+1)),
 (-4*(K-L),-2*(9*K+9*L-84*Pp+76))]]
print('true radial and opposing-offset coefficients certified',flush=True)
u=Symbol('u')
K0=3-2*Pp+(2*Pp+3)*u/3
L0=-2*Pp-Rational(1,3)-(2*Pp+1)*u/3
gH=expand(homogeneous(Gs[19],2).subs(freeze).subs(V,Nv).subs({I:0,J:0,Rr:0,W:0,q:0}))
H=3*K*L+6*K*Pp+K+6*L*Pp-9*L-48*Pp**2+84*Pp+3
assert expand(gH+2*H)==0
low3=2*(K-L)*u+9*K+9*L-84*Pp+76
r=Poly(resultant(H.subs({K:K0,L:L0}),low3.subs({K:K0,L:L0}),Pp),u,domain='QQ').primitive()[1].monic()
B=4*u**6-2569*u**4-25080*u**3-168525*u**2+1158300
assert r==Poly(B/4,u,domain='QQ')
from sympy.polys.galoistools import gf_pow_mod, gf_gcd, gf_sub
from sympy.polys.domains import ZZ
p=47
f=[int(c)%p for c in Poly(B,u).all_coeffs()]
assert f[0] and len(f)==7
assert gf_pow_mod([1,0],p**6,f,p,ZZ)==[1,0]
for d in (2,3):
 assert gf_gcd(f,gf_sub(gf_pow_mod([1,0],p**d,f,p,ZZ),[1,0],p,ZZ),p,ZZ)==[1]
print('degree-six u-eliminant irreducible mod47',flush=True)
print('MF25_LAMBDA_CANCEL_RADIAL_SIXTH_639_OK',flush=True)
