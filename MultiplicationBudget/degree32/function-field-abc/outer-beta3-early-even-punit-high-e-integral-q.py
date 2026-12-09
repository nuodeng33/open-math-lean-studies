"""Exclude high-e t poles and bounded zero-q residue on the odd p-unit chart."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-e-poles.py').read_text())

Jd,Hd=symbols('jshift hshift')
vt=Matrix([Hd,-2*Hd,Jd,10*Hd-Q(1,2)])
assert gb1([g.subs({a:1,l:-2}) for g in [e6,e10,*list(Hmix*vt+src)]],(Jd,Hd,i,b,r))
print('266: faster t is excluded with integral q as well, without an H23 q-slope assumption.')

# Bounded q=0 residual: exact weight-five sources from the original rows.
assert expand(frozen_high(19,1)+Q(3,2)*d[4]**2*delta0)==0
assert expand(frozen_high(15,1)+Q(7,2)*d[4]**3*delta0)==0
def qzero(expr):return expand(expr.subs(q,0))
T0=qzero(H15d)+(3*t-7)/2
Z19=qzero(diff[19])-Q(3,2)
Z23=qzero(diff[23])
Z17=qzero(diff[17])
E0=qzero(E18)
xi=symbols('xi')
# If a=0 then l!=0; after l=Delta=1, H17/H23/H19 pin H,K,V.
zeroVec={a:0,l:1,t:5,Hh:0,Kh:-Q(1,4),Vh:0}
assert all(expand(z.subs(zeroVec,simultaneous=True))==0 for z in (E0,Z17,Z23,Z19))
assert expand(T0.subs(zeroVec,simultaneous=True))==10

sub={a:1,Hh:xi,Kh:xi*l,Vh:xi*(6*l-18)}
cert=groebner([expand(g.subs(sub,simultaneous=True)) for g in (E0,Z19,T0)],
              xi,t,l,domain=QQ)
assert list(cert)==[xi-l/8+Q(3,16),t-5*l/6,expand((l-2)**2)]
v0=Matrix([Q(1,16),Q(1,8),Jd,-Q(3,8)])
assert gb1([g.subs({a:1,l:2}) for g in [e6,e10,*list(Hmix*v0+src)]],(Jd,i,b,r))
print('266: bounded zero-q residue has no lift at e>2/3, including a=0.')
