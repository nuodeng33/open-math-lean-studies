"""Original high-row determinant and bounded t=0/exceptional q supports."""
from pathlib import Path
from itertools import combinations
from sympy import solve, factor
exec(Path(__file__).with_name('outer-beta3-early-even-punit-bounded-zero-q.py').read_text())

Hh,Kh,Jh,Vh=H0,K0,JH,V0
ns={h:Hh,k:Kh,J0:Jh,v:Vh}
G={n:expand(sum(row.subs(p,1)*q**x*t**y for (nn,(x,y)),row in out.items() if nn==n)) for n in [17,15,23,19]}
E18=a*(10-72*q+120*q*q+6*t-64*q**3+6*q*r)+l*(-15+36*q-20*q*q+3*t)-2*i*q
P18=Poly(H[18].subs(d[5],D7exact),q,t)
for (jj,jt), Cij in P18.terms():
    first=0
    for powers, value in Poly(Cij,*conv).terms():
        base=sum(conv[z][1]*j for z,j in zip(conv,powers))
        inc=sum(conv[z][2]*j for z,j in zip(conv,powers))
        assert base>=0 and base+2*inc>=2
        if (base,inc)==(0,1):
            for z,j in zip(conv,powers):
                value*=conv[z][0]**j
            first+=value
    assert expand(first.subs(p,1)-Poly(E18,q,t).coeff_monomial(q**jj*t**jt))==0

diff={n:expand(f.subs(shift,simultaneous=True)) for n,f in G.items()}
for n in diff:
    assert expand(diff[n].subs({Hh:0,Kh:0,Jh:0,Vh:0})-(U*E18/2 if n==15 else 0))==0
combo=expand(diff[15]+4*a*diff[17])
assert not combo.has(Jh)
assert diff[17].coeff(Jh)==-2*q
Smat=Matrix([diff[23],diff[19],combo]).jacobian([Hh,Kh,Vh])
i0=solve(E18,i)[0]
det=cancel(Smat.det(method='domain-ge').subs(i,i0))
S0=40*a*a*q*q-90*a*a*q+42*a*a+15*a*l*q-3*a*l+3*l*l
D=t*S0-25*a*(2*a+l)*(q-1)*(2*q-1)
assert expand(det-96*D)==0
assert expand(D.subs(q,1)-t*(-8*a*a+12*a*l+3*l*l))==0
assert expand(2*D.subs(q,Q(1,2))-t*(14*a*a+9*a*l+6*l*l))==0
assert expand(D.subs(a,0)-3*l*l*t)==0
assert expand(D.subs(l,-2*a)-20*a*a*t*(2*q*q-6*q+3))==0
assert all(Poly(F,z).is_irreducible for F,z in [
    (3*l*l+12*l-8,l),(6*l*l+9*l+14,l),(2*q*q-6*q+3,q)])
print('262: corrected high determinant and intrinsic quadratic exceptions verified.')

# At t=0, rank-check the homogeneous differences including the four low rows.
i00=i0.subs(t,0)
g0={n:expand(z.subs(ns,simultaneous=True).subs({t:0,U:0})) for n,z in G.items()}
Jsol=solve(g0[17],Jh)[0]
Vsol=solve(g0[23],Vh)[0]
assert expand((g0[19]+(1-q)*g0[23])+6*(2*a+l)*Kh-(80*a*q*q-240*a*q+96*a-12*l)*Hh)==0
ev=[e6,e10]
ll=[f.subs(ns,simultaneous=True).subs(U,0) for f in lls]
for q0 in [1,Q(1,2)]:
    es={Jh:Jsol.subs(q,q0),Vh:Vsol.subs(q,q0),i:i00.subs(q,q0)}
    K2=Matrix([expand(g.subs(q,q0).subs(es,simultaneous=True))
               for g in ll+list(g0.values())]).jacobian([Hh,Kh])
    ds=maxminors(K2)
    fs=[g.subs(i,es[i]) for g in ev]+ds
    assert gb1([g.subs({a:0,l:1}) for g in fs],(b,r))
    assert gb1([g.subs(a,1) for g in fs],(b,l,r))
print('262: both resonant q values have rigid profile even at t=0.')

zq=symbols('zq')
def numerator(f):
    num,den=cancel(f).as_numer_denom()
    mono=Poly(den,q,b,r).terms()
    assert len(mono)==1 and mono[0][0][1:]==(0,0)
    return num
for evenScale, oddScale in [({a:0,l:1},{Hh:1,Kh:-2}),({a:1,l:-2},{Hh:0,Kh:1})]:
    eqs=[g.subs(i,i00).subs(evenScale) for g in ev]
    eqs += [f.subs({Jh:Jsol,Vh:Vsol,i:i00},simultaneous=True).subs(evenScale).subs(oddScale) for f in ll]
    assert gb1([numerator(g) for g in eqs]+[zq*q-1],(zq,b,r,q))
print('262: the remaining t=0 kernel directions are ruled out after saturation by q.')
