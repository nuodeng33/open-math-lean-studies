"""Descend the non-rigid bounded p-unit constraints to intrinsic r/p² projections."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-bounded-rigidity.py').read_text())

scale=symbols('lamScale')
rot={a:scale*a,l:scale*l,i:scale*i}
from sympy import diag
assert (Hmix.subs(rot,simultaneous=True)*diag(1,1,1,scale)-
        diag(1,scale,scale,scale)*Hmix).applyfunc(expand)==Matrix.zeros(4)
for idx in (23,19):
    assert expand(diff[idx].subs({**rot,Vh:scale*Vh},simultaneous=True)-scale*diff[idx])==0
A1,L1,I1=nv
evnorm={a:A1,l:L1,i:I1}
N=Hmix.subs(evnorm,simultaneous=True)
F16=Poly(N.det(method='domain-ge'),b,r).primitive()[1].as_expr()
assert Poly(F16,b,r).total_degree()==16
rows=(0,1,2)
NP=N.extract(rows,[1,2,3])
dP=expand(NP.det(method='domain-ge'))
assert Poly(dP,b,r).total_degree()==10
vec=-(NP.adjugate()*N.extract(rows,[0]))
kP,jP,vP=map(expand,vec)
qP=cancel(((18*A1-3*L1)*dP-3*A1*kP+vP)/(40*A1*dP))
qn,qd=qP.as_numer_denom()
assert [Poly(z,b,r).total_degree() for z in (qn,qd)]==[15,14]
# The identities (not choices of square-root coordinates) identify q and the second polynomial.
assert expand(diff[23]+2*(40*a*q-18*a+3*l)*Hh+6*a*Kh-2*Vh)==0
assert expand(diff[19]+2*((62*a+3*l)*q-30*a+3*l)*Hh+6*(a*q+a+l)*Kh-2*(q-1)*Vh)==0
T19=Poly(expand(diff[19].subs({**evnorm,Hh:dP,Kh:kP,Jh:jP,Vh:vP},simultaneous=True)),q)
assert T19.degree()==1
Q30=expand(T19.nth(1)*qn+T19.nth(0)*qd)
assert Poly(Q30,b,r).total_degree()==30

def factors_of_projection(g):
    res=Poly(resultant(F16,g,b),r)
    assert not res.is_zero
    return res.factor_list()[1]
def check_projection(g,sizes):
    ff=factors_of_projection(g)
    assert sorted((u.degree(),m) for u,m in ff)==sizes
    odd=[u.monic() for u,_ in ff if u.degree()%2]
    assert odd==[Poly(P3r,r).monic()]
    G=groebner([F16,g,P3r],b,r,domain=QQ)
    assert G.reduce(expand((b-rb0)**2))[1]==0
    assert all(cmod(z.subs(b,rb0))==0 for z in nv)
    return ff
check_projection(dP,[(3,2),(6,2),(40,1),(48,1)])
print('263: lost mixed pivot projects only to even degrees or the excluded low-rank cubic.',flush=True)
check_projection(Q30,[(3,8),(6,8),(48,2),(134,1)])
print('263: regular mixed pivot projects only to even degrees or the excluded low-rank cubic.',flush=True)
