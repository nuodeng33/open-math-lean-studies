"""No truncation: exact affine elimination before evaluating q-poles."""
from pathlib import Path
from sympy import Rational
src=Path(__file__).with_name('outer-beta3-exact-high-weights.py').read_text()
exec(src[:src.index('for n,expr in H.items():')])
a,b=(Poly(H[n].subs(d[5],D7exact),q,t) for n in (23,19))
assert all({ij for ij,u in E.terms() if u}=={(0,0),(1,0)} for E in (a,b))
m=symbols('m')
lam=-10*d[2]+Rational(15,4)*Y[2]
delta=Rational(7,12)*Y[2]*Y[3]-Rational(2,3)*Y[5]
change={d[3]:(m+3*Y[3])/8}
S=a.coeff_monomial(q)
assert expand(S.xreplace(change)-(lam*m+delta))==0
Xi=expand((b.coeff_monomial(q)-a.coeff_monomial(1)).xreplace(change))
R=Poly(Xi,m)
assert R.degree()==3 and not Xi.has(d[7],d[9])
assert R.coeff_monomial(m**3)==-Rational(5,64) and R.coeff_monomial(m**2)==0
coeff=R.coeff_monomial(m)
const=expand(R.coeff_monomial(1)-5*d[2]**3*Y[3])
xs=(d[2],d[4],*(Y[j] for j in range(2,13)))
for exp,c in Poly(const,*xs).terms():
    if c: assert sum(j*e for j,e in enumerate(exp[2:],2))>=5
for exp,c in Poly(coeff,*xs).terms():
    if not c: continue
    frozen=sum(j*e for j,e in enumerate(exp[2:],2))
    a0=exp[0]
    # d4 has any strictly positive valuation. Require v(coeff)>e for 0<e<2.
    assert frozen>=0 and frozen+2*a0>=2
    assert (frozen>0 or frozen+2*a0>2 or exp[1]>0)
assert expand(b.as_expr()-q*a.as_expr()+q*q*S-q*Xi.subs(m,8*d[3]-3*Y[3])-b.coeff_monomial(1))==0
print('209: exact H23 slope and H19 minus q*H23 verified.')
print('209: Xi=5*d2^3*Y3 - 5*m^3/64 + O(weight >=5) + m*coefficient of weight >e at p=0.')
