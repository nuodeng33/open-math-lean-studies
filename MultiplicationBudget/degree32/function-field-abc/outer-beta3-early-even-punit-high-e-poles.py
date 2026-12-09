"""Frozen fifth-order source on the odd p-unit chart rules out q poles."""
from pathlib import Path
from math import prod
exec(Path(__file__).with_name('outer-beta3-early-even-punit-next-gap.py').read_text())
F=V['F']
m0=8*d[3]-3*Y[3]
delta0=(7*Y[2]*Y[3]-8*Y[5])/12
pa=Poly(H[17].subs(d[5],D7exact),q,t)
pc=Poly(H[23].subs(d[5],D7exact),q,t)
assert expand(pa.coeff_monomial(q**3)+8*m0)==0
assert expand(pc.coeff_monomial(q)-((-10*d[2]+15*Y[2]/4)*m0+delta0))==0
print('265: exact q-cubic H17 and affine H23 feedback coefficients verified.')

frozen={**fix,d[2]:0,d[6]:0,d[10]:0}
def frozen_high(n,mon):
    ev=expand((H[n]-(Y[3]*H[18]/2 if n==15 else 0)).subs(d[5],D7exact).subs(frozen,simultaneous=True))
    coeff=Poly(ev,q,t).coeff_monomial(mon)
    return expand(sum(co*prod(z**pw for z,pw in zip(conv,pows)) for pows,co in Poly(coeff,*conv).terms()
                      if sum(conv[z][1]*pw for z,pw in zip(conv,pows))==5))
for n,mon,want in [(23,q,delta0),(19,q,2*d[4]*delta0),
                   (15,q**3,4*delta0),(15,t,Q(3,2)*d[4]*delta0)]:
    assert expand(frozen_high(n,mon)-want)==0
assert frozen_high(23,1)==0

B0={a:0,l:0,i:0,p:1,h:3*U/8,k:U/4,J0:r*U/8,v:0,u:F/3-7*A*U/24}
fr=[expand(f0.subs(B0,simultaneous=True)) for f0 in
    [expr(lo[5]),expr(lo[3])-U*expr(lo[6])/8,expr(lo[7])-U*expr(R10)/4,expr(lo[11])]]
assert expand((expr(lo[9])+V['nu']*expr(R10)).subs(B0,simultaneous=True))==0
D0=(7*A*U-8*F)/12
src=Matrix([f0.subs({A:0,F:-Q(3,2)}) for f0 in fr])
assert (Matrix(fr)-D0*src).applyfunc(expand)==Matrix.zeros(4,1)

# High homogeneous differences used on the selected extremal monomials.
assert expand(diff[17].coeff(t)-3*(2*Hh+Kh))==0
assert expand(diff[17].coeff(q,3)+64*Hh)==0
assert expand(diff[23].coeff(q)+80*a*Hh)==0
assert expand(diff[19].coeff(q)-2*(-62*a*Hh-3*a*Kh-3*l*Hh+Vh))==0
H15d=expand(diff[15]-U*E18/2)
assert expand(H15d.coeff(t)-3*(-6*a*Hh+a*Kh+l*Hh+Vh))==0
assert expand(H15d.coeff(q,3)-192*a*Hh)==0
theta=symbols('theta')
norm={a:1,Hh:Q(1,80),Kh:l/80,Vh:(6*l-18)/80}
Ftie=4+Q(3,2)*theta+(H15d.coeff(q,3)+theta*H15d.coeff(t)).subs(norm,simultaneous=True)
assert expand(Ftie-Q(64,5)-(theta*(6+3*l)-64)/10)==0
print('265: tied poles force the nonzero fifth-order obstruction 64*Delta/5.')

Jd=symbols('jshift')
v1=Matrix([Q(1,80),-Q(1,40),Jd,-Q(3,8)])
assert gb1([g.subs({a:1,l:-2}) for g in [e6,e10,*list(Hmix*v1+src)]],(Jd,i,b,r))
print('265: faster t with a q pole is excluded by the exact inhomogeneous low system.')
