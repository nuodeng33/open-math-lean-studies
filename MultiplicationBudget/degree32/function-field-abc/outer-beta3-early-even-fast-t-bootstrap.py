"""Exact weight bounds for bootstrapping off the slower-q fast-t equations."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-pole-threshold.py').read_text())
Q17=expand((P[17].coeff_monomial(q*q)+Q(20,3)*T17).xreplace(change))
assert not Q17.has(d[7],d[9])
def slopes(expr, intercept, slope):
    for u,v in monomials(expr):
        assert u>=intercept and u+Q(2,3)*v>=intercept+Q(2,3)*slope
slopes(Poly(Q17,m).nth(0),3,2)
for j in range(1,Poly(Q17,m).degree()+1):
    slopes(Poly(Q17,m).nth(j),0,0)
for expr in (Z2,B):
    slopes(Poly(expr,m).nth(0),3,3)
print('220: removing T17 from H17 q² and reusing the affine H19 identity yields the bootstrap bounds.')
