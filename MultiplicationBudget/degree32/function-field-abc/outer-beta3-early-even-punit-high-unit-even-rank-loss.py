from pathlib import Path
from sympy import CRootOf
exec(Path(__file__).with_name('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())

# Original even-rank loss 259. An odd residue forces P3r and rb0,
# and the common row then forces i=0; P6r is intrinsically even.
rho=CRootOf(P3r,r,0)
Kr=QQ.algebraic_field(rho)
assert Poly(P3r,r,domain=QQ).is_irreducible
for g in [e6,e10]:
    f=expand(g.subs({a:1,i:0,b:rb0},simultaneous=True))
    assert rem(f,P3r,r)==0
tt=factor(solve(E18.subs({a:1,i:0},simultaneous=True),t)[0])
assert cancel(E18.subs({a:1,i:0},simultaneous=True).subs(t,tt))==0
z0,w0=(expand(f.subs(t,tt)) for f in [z,w])
A=Matrix([z0,w0]).jacobian((Hh,Kh))
v=-Matrix([z0,w0]).subs({Hh:0,Kh:0},simultaneous=True)
dd=factor(A.det())
HH=factor((A[1,1]*v[0]-A[0,1]*v[1])/dd)
KK=factor((A[0,0]*v[1]-A[1,0]*v[0])/dd)
VV=factor(R.subs(a,1).subs({Hh:HH,Kh:KK},simultaneous=True))
JJ=factor(J.subs(t,tt).subs({Hh:HH,Kh:KK},simultaneous=True))
print('271 generic rank-one high solved; det degree:',Poly(dd.as_numer_denom()[0],q,l,r).total_degree(),flush=True)
def fieldpoly(f):
    f=rem(expand(f),P3r,r)
    return Poly(f.subs(r,rho),q,l,domain=Kr)
guard=fieldpoly(q*(q-1)*(2*q-1)*(l+2)*dd.as_numer_denom()[0]*tt.as_numer_denom()[0]).sqf_part()
pols=[]
small={a:1,i:0,b:rb0}
for f in Hmix*Matrix([HH,KK,JJ,VV])+src:
    num,den=cancel(f.subs(small,simultaneous=True)).as_numer_denom()
    Dcheck=fieldpoly(den)
    while Dcheck.total_degree()>0:
        g=Dcheck.gcd(guard)
        assert g.total_degree()>0
        Dcheck=Dcheck.exquo(g)
    fi=fieldpoly(num)
    if fi.is_zero: continue
    while True:
        g=fi.gcd(guard)
        if g.total_degree()==0: break
        fi=fi.exquo(g)
    pols.append(fi.monic())
print('271 polynomials',[(f.total_degree(),len(f.terms())) for f in pols],flush=True)
G=groebner(pols,q,l,domain=Kr,order='grevlex',method='buchberger')
print('271 rank-one basis',[f.total_degree() for f in G.polys],flush=True)
assert [f.total_degree() for f in G.polys] == [5]*6
assert G.reduce(guard.as_expr())[1]==0
print('271 rank-one generic q contradiction certified')
