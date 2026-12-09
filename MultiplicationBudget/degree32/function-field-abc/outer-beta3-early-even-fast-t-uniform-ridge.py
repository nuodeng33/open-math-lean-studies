"""Exact mixed H18/H17 removal giving the uniform fast-t ridge."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-tied-uniform.py').read_text())
T18=P[18].coeff_monomial(t)
assert expand(c7+Q(2,3)*T18)==0
for power in range(4):
    lower(P[18].coeff_monomial(q**power).xreplace(change),ends_e)
DX=Poly(expand(B-d[4]**2*(lam*m+delta)/2),m)
# v(m)>=5-e. Check all terms against 3+3e by affine endpoints.
for j1 in range(DX.degree()+1):
    for u,v in monomials(DX.nth(j1)):
        def gap(ee):
            return u+ee*v+j1*(5-ee)-(3+3*ee)
        assert gap(Q(2,3))>=0 and gap(2)>=0
        assert gap(Q(2,3))>0 or gap(2)>0
print('224: c7=-2*T18/3 exactly; B-p²*S/2 exceeds 3+3e at the bootstrapped order of m.')
