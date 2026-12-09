"""Denominator-free small-q identities and the delayed q,p obstruction."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-unit-q.py').read_text())
pp,qq,zz,SS,DD,xxi,TT,BB=symbols('pp qq zz SS DD xxi TT BB')
c=zz-pp
F=(qq+c)*(qq-2*pp)-pp**2/2
assert expand(F-(qq**2-3*pp*qq+Q(3,2)*pp**2+zz*(qq-2*pp)))==0
assert expand((F*SS-(qq+c)*xxi-TT-BB)-((qq+c)*DD-pp**2*SS/2-TT-BB)- (qq+c)*((qq-2*pp)*SS-xxi-DD))==0
assert expand((-Q(3,4)*(2*pp*SS+xxi+2*DD)).subs(DD,(qq-2*pp)*SS-xxi)-(Q(3,4)*xxi-Q(3,2)*(qq-pp)*SS))==0
assert expand(4*F.subs({pp:1,zz:0})-((2*qq-3)**2-3))==0
assert F.subs({zz:1,pp:-2,qq:-2})==0
# Intact constant-in-t R after assigning both q and p order >=2e.
wb=dict(boxes); wb[d[4]]=(0,2)
for power in range(4):
    for ex,cc in Poly(E.coeff_monomial(q**power),*wb).terms():
        if not cc: continue
        base=sum(z[0]*n for z,n in zip(wb.values(),ex))
        inc=2*power+sum(z[1]*n for z,n in zip(wb.values(),ex))
        assert base>=3 and base+Q(2,3)*inc>=5
print('226: delayed q,p force a unique t lead; the earlier pivot loss has discriminant 3.')
