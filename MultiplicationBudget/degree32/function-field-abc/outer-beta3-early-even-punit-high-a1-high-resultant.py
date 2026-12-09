from pathlib import Path
import json
from sympy import Rational, GF
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
from math import prod
from sympy import resultant
u=symbols('freeLow')
vv=symbols('H0 H1 K0 K1 J0 J1 V0 V1')
sk={Hh:vv[0]+vv[1]*u,Kh:vv[2]+vv[3]*u,Jh:vv[4]+vv[5]*u,Vh:vv[6]+vv[7]*u,a:1}
EV=expand(E18.subs(sk,simultaneous=True))
Ct=EV.coeff(t)
assert Ct!=0 and not Ct.has(q,u,*vv)
Tlat=cancel(-EV.subs(t,0)/Ct)
Vlat=[Poly(expand(h.subs(sk,simultaneous=True).subs(t,Tlat)),q,u) for h in [high23,high17,high19]]
bd=[(f.degree(q),f.degree(u)) for f in Vlat]
print("279 symbolic uniform q/u degree bounds",bd,"constant t pivot",Ct,flush=True)
assert bd==[(1,1),(3,1),(1,1)], bd
D0=json.loads(Path('mf277-exact-linear-b.json').read_text())
p0=107; r0=102; b0=89
u=symbols('freeLow')
def redc(a0):
    A=QQ.convert(a0)
    return int(A.numerator)*pow(int(A.denominator),-1,p0)%p0
def descend(coeffs, x):
    acc=0
    for c in coeffs:
        acc=(x*acc+redc(Rational(c)))%p0
    return acc
assert descend(D0["P61"],r0)==0
dp=descend(D0["den"],r0)
assert dp != 0 and b0*dp%p0==descend(D0["num"],r0)
def redexpr(E,*vs):
    P0=Poly(expand(E),*vs,domain=QQ)
    return sum(redc(c0)*prod(v**j for v,j in zip(vs,jj)) for jj,c0 in P0.terms())
AA=Matrix([e6,e10]).jacobian((a,l,i))
cv=AA[0,:].cross(AA[1,:]).subs({r:r0,b:b0})
A1,L1,I1=map(redc,cv)
assert A1
low0={a:1,l:L1*pow(A1,-1,p0)%p0,i:I1*pow(A1,-1,p0)%p0,r:r0,b:b0}
M=Hmix.subs(low0,simultaneous=True).applyfunc(redc)
S0=src.subs(low0,simultaneous=True).applyfunc(redc)
B3=M[:3,:3]
D3=int(B3.det())%p0
assert D3
Hi=B3.adjugate()*pow(D3,-1,p0)*(-S0[:3,0]-M[:3,3]*u)
H0,K0,J0=[redexpr(z0,u) for z0 in Hi]
sb={**low0,Hh:H0,Kh:K0,Jh:J0,Vh:u}
assert all(redexpr(z0,u)==0 for z0 in (M*Matrix([H0,K0,J0,u])+S0))
E=E18.subs(sb,simultaneous=True)
tcoef=redexpr(E.coeff(t),q,u)
assert tcoef and not tcoef.has(q,u)
t0=redexpr(-E.subs(t,0)*pow(int(tcoef),-1,p0),q,u)
Z=[redexpr(z0.subs(sb,simultaneous=True).subs(t,t0),q,u) for z0 in [high23, high17, high19, high15]]
print('278 high rows at GF107',Z,flush=True)
G=groebner(Z,q,u,modulus=p0)
print('278 GF107 high directly',list(G),flush=True)
v=symbols('guardInv')
GG=groebner([*Z,v*q*t0-1],v,q,u,modulus=p0)
print('278 GF107 high saturated',list(GG),flush=True)
Q1=Poly(resultant(Z[0],Z[1],u),q,modulus=p0)
Q2=Poly(resultant(Z[0],Z[2],u),q,modulus=p0)
# Bound preservation from the exact rank-three affine origin above;
# all denominators used are units at the chosen residue homomorphism.
assert (Q1.degree(),Q2.degree())==(4,2)
rr=int(Q1.resultant(Q2))%p0
assert rr==53
print("279 characteristic-zero nonvanishing certificate: full degrees 4 and 2, resultant 53 mod 107.",flush=True)
