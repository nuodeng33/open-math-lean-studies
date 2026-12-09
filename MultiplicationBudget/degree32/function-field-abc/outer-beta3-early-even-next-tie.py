"""Untruncated high combination for the small-e / strong q-pole cone of 209."""
from pathlib import Path
from sympy import Rational as Q
src=Path(__file__).with_name('outer-beta3-h23-second-weight.py').read_text()
exec(src[:src.index("print('209:")])
P={j:Poly(H[j].subs(d[5],D7exact),q,t) for j in (15,17,18,19,23)}
E=Poly(P[15].as_expr()-(4*d[2]-Y[2])*P[17].as_expr()-(4*d[3]-Y[3])*P[18].as_expr(),q,t)
assert expand(E.coeff_monomial(q**3)-Q(64,5)*delta+Q(44,5)*S)==0
A0=P[23].coeff_monomial(1)
B1=P[19].coeff_monomial(q)
Z=expand((E.coeff_monomial(t)-Q(3,4)*(A0+B1)).xreplace(change))
assert not any(Z.has(d[j]) for j in range(3,13))
R=Poly(Z,m)
assert R.degree()<=3
xs=(d[2],*(Y[j] for j in range(2,13)))
def wt(exp): return sum(j*v for j,v in enumerate(exp[1:],2))
F=expand(R.coeff_monomial(1)+Q(5,4)*d[2]**3*Y[3])
assert all(wt(exp)>=5 for exp,c in Poly(F,*xs).terms() if c)
for exp,c in Poly(R.coeff_monomial(m),*xs).terms():
    if c:
        w=wt(exp); n=exp[0]
        assert w>=0 and w+2*n>=2 and (w>0 or w+2*n>2)
# Quadratic and cubic terms in m need only integral coefficients.
assert set(R.as_expr().free_symbols)<={m,*xs}
print('210: Q_R=(64*Delta-44*S)/5.')
print('210: T_R-(3/4)(A0+B1) has initial coefficient -5/4*d2^3*Y3 in the stated cone.')
# The q² coefficient also vanishes at its first weight on the tied p0 profile.
boxes={d[2]:(0,1),d[3]:(3,0),d[4]:(0,0),d[6]:(0,1),
       d[7]:(3,0),d[8]:(0,0),d[9]:(3,1),d[10]:(0,1),d[11]:(3,0),d[12]:(0,0)}
boxes.update({Y[j]:(j,0) for j in range(2,13)})
C2=Poly(E.coeff_monomial(q*q),*boxes)
lead=0
for powers,c in C2.terms():
    if not c: continue
    m0=sum(boxes[z][0]*ee for z,ee in zip(boxes,powers))
    n0=sum(boxes[z][1]*ee for z,ee in zip(boxes,powers))
    assert m0>=3 and m0+2*n0>=5
    if (m0,n0)==(3,1):
        for z,ee in zip(boxes,powers): c*=z**ee
        lead+=c
assert expand(lead.subs({d[4]:0,d[7]:0,d[3]:3*Y[3]/8}))==0
print('210: q² coefficient cancels at e+3, including at gamma=2e.')
