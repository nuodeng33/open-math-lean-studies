from pathlib import Path
root=Path(__file__).resolve().parent
base=root/'mf579-simultaneous-quad-branch-membership.py'
s=base.read_text().split('degree2=homogeneous(Gs[15]')[0]
__file__=str(base)
exec(compile(s,str(base),'exec'))
freeze={U:0,Z:0,T:0,Bb:1,S0:0,X:0}
Nv=3*K+3*L-18*Pp
dA=Symbol('alpha'); rr,ww=symbols('rr ww')

col=[]
for n in [5,6,3]:
 g=expand(homogeneous(Ls[n],2).subs(freeze).subs(V,Nv).subs({I:3*rr+dA,J:3*rr-dA,Rr:rr,W:ww,q:0},simultaneous=True))
 col.append((factor(g.coeff(dA,1).subs({rr:0,ww:0})),factor(g.coeff(rr,1).subs({dA:0,ww:0}))))
assert [tuple(map(expand,r)) for r in col]==[tuple(map(expand,r)) for r in [
 (4*Pp,-6*(K+2*Pp)),
 (-4*Pp,-6*(L+2*Pp)),
 (-4*(K-L),-2*(9*K+9*L-84*Pp))]]

gH=expand(homogeneous(Gs[19],2).subs(freeze).subs(V,Nv).subs({I:0,J:0,Rr:0,W:0,q:0}))
assert expand(gH+6*((K+2*Pp)*(L+2*Pp)-20*Pp**2))==0
u=Symbol('u')
K0=(2*u/3-2)*Pp
L0=(-2*u/3-2)*Pp
assert expand(-3*gH.subs({K:K0,L:L0})/8+Pp**2*(u**2+45))==0
for n,X0 in ((17,K+2*Pp),(18,L+2*Pp)):
 f=homogeneous(Gs[n],3).subs(freeze).subs(V,Nv).subs({I:0,J:0,Rr:0,W:0,q:0})
 b=homogeneous(Gs[n],2).coeff(W).subs(freeze).subs(V,Nv).subs({I:0,J:0,Rr:0,q:0})
 assert expand(f+W*b-40*Pp**3-(3*W-15*Pp**2)*X0)==0
print('exact quadratic class -45 for radial and 5 for cubic P-leading case')
print('MF25_P_LEAD_NO_GEOMETRIC_LEADERS_640_OK',flush=True)
