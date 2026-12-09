"""Exact high O(Delta) pivot on the bounded q,t unit chart."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-e-poles.py').read_text())

# Recover frozen O(Delta) sources in the original rows, after p and Delta
# are normalized to one. H17/H18 here are at weights 5-e and 2e.
expected = {19:2*q-Q(3,2), 23:q, 15:4*q**3-10*q*q+10*q-Q(7,2)+3*t/2}
for n, want in expected.items():
    G = expand((H[n]-(Y[3]*H[18]/2 if n==15 else 0)).subs(d[5],D7exact).subs(frozen,simultaneous=True))
    obs=sum(q**j*t**k*frozen_high(n,q**j*t**k).subs(d[4],1) for (j,k),co in Poly(G,q,t).terms())
    assert expand(obs-want*delta0)==0, (n, factor(obs/delta0))

high17=diff[17]
high23=diff[23]+expected[23]
high19=diff[19]+expected[19]
high15=H15d+expected[15]
assert [expand(row.coeff(z)) for row,z in [(E18,i),(high17,Jh),(high23,Vh)]]==[-2*q,-2*q,2]
assert not high17.has(i,Vh) and not high23.has(i,Jh)
E=solve(E18,i)[0]
J=solve(high17,Jh)[0]
R=solve(high23,Vh)[0]
sub={i:E,Jh:J,Vh:R}
z=expand(high19.subs(sub,simultaneous=True))
w=expand(high15.subs(sub,simultaneous=True)+4*(q-1)*z)
qcrit=(q-1)*(2*q-1)
assert expand(z-((a*(80*q*q-240*q+96)-12*l)*Hh-6*(2*a+l)*Kh-q*q+3*q-Q(3,2)))==0
assert expand(w-(-Q(5,2)*qcrit*(80*a*Hh-1)+t*(24*(((5*q-1)*a+l)*Hh+a*Kh)+3*(1-q)/2)))==0

def coeffmat(z,w):
    return Matrix([z,w]).jacobian((Hh,Kh))
v0=[expand(f.subs({a:0,l:1},simultaneous=True)) for f in [z,w]]
assert expand(coeffmat(*v0).det()-144*t)==0
z,w=(expand(f.subs(a,1)) for f in [z,w])
mat=coeffmat(z,w)
S=3*l*l+15*l*q-3*l+40*q*q-90*q+42
assert expand(mat.det()-48*(t*S-25*(2+l)*qcrit))==0
rhs=Matrix([-z.subs({Hh:0,Kh:0}),-w.subs({Hh:0,Kh:0})])
minor=Matrix.hstack(rhs,mat[:,1]).det()
assert cancel(minor.subs(t,25*(2+l)*qcrit/S)+45*(l+2)**3*qcrit/S)==0
print('268: the nonresonant singular high system is inconsistent (exact augmented minor).')

assert S.subs(l,-2).expand()==20*(2*q*q-6*q+3)
assert [Poly(f,v,domain=QQ).is_irreducible for f,v in [(S.subs(l,-2),q),(S.subs(q,1),l),(S.subs(q,Q(1,2)),l)]]==[True]*3
print('268: all three singular high resonances require intrinsic quadratic fields; a=0 has determinant 144*t.')
print('268: all five correction coordinates have unique rational recovery on the remaining odd high-e unit chart.')

# A failed coefficient of K in z at l=-2 does not force a new chart:
# the other high equation fixes K, and H23 fixes V.  This is exactly
# the low-incompatible vector separately certified in 265.
hface={l:-2,Hh:Q(1,80),Kh:-Q(1,40)}
assert all(expand(f.subs(hface,simultaneous=True))==0 for f in [z,w])
assert expand(R.subs({**hface,a:1},simultaneous=True)+Q(3,8))==0
assert gb1([g.subs({a:1,l:-2}) for g in [e6,e10,*list(Hmix*v1+src)]],(Jd,i,b,r))
print('268: the regular l=-2 unit face is excluded by the original inhomogeneous low rows.')

Xj=symbols('Xj')
for q0,H0,K0,V0 in [(1,0,Q(1,12),-Q(1,2)),(Q(1,2),-Q(1,32),Q(1,48),-Q(11,32))]:
    fix0={a:0,l:1,q:q0,Hh:H0,Kh:K0}
    assert all(expand(f.subs({q:q0,Hh:H0,Kh:K0},simultaneous=True))==0 for f in v0)
    assert expand(R.subs(fix0,simultaneous=True)-V0)==0
    rows=[expand(f.subs({a:0,l:1},simultaneous=True)) for f in [e6,e10,*list(Hmix*Matrix([H0,K0,Xj,V0])+src)]]
    G=groebner(rows,Xj,i,b,r,domain=QQ,order='grevlex',method='f5b')
    assert list(G)==[1]
print('268: the two bounded q resonances on the a=0 chart are also excluded.')
