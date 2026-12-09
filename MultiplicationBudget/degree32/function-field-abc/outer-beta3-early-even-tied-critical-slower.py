"""Extend the critical-order conclusion on the tied p0 chart down to gamma=e."""
from pathlib import Path
p=Path(__file__).with_name('outer-beta3-early-even-tied-slower.py')
exec(p.read_text())
def monomials(expr):
    for exp,c in Poly(expand(expr),*weights).terms():
        if not c: continue
        yield (sum(weights[z][0]*ee for z,ee in zip(weights,exp)),
               sum(weights[z][1]*ee for z,ee in zip(weights,exp)))
for w0,w1 in monomials(c7.xreplace(change)):
    assert w0>=0 and w0+2*w1>=2
for X in (Z2,B):
    J=Poly(X,m)
    for w0,w1 in monomials(J.coeff_monomial(1)):
        assert w0+Q(2,3)*w1>Q(13,3)
        assert w0+w1>=5 and w0+2*w1>=5
    for w0,w1 in monomials(J.coeff_monomial(m)):
        assert w0>=0 and w0+2*w1>=2
    for i0 in range(2,int(J.degree())+1):
        for w0,w1 in monomials(J.coeff_monomial(m**i0)):
            assert w0>=0 and w0+2*w1>=0
print('216: residual constant terms are above 13/3 at e=2/3 and at least min(5,3+2e) until e=2.')
print('216: linear coefficients and the T17 multiplier have order at least e over the full order range.')
