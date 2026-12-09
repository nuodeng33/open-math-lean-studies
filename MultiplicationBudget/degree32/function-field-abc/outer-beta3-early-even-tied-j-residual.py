"""Exact J=8*d11-d8*Y3 emergence on the slow tied profile."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-bootstrap.py').read_text())
Q1=E.coeff_monomial(q)
c19=Q1.coeff(d[9])/2
X=expand(Q1-c19*B1)
c17=X.coeff(d[7])/3
X=expand((X-c17*T17).xreplace(change))
assert not X.has(d[7],d[9])
J=8*d[11]-d[8]*Y[3]
X=Poly(X,m)
slopes(X.nth(0)-2*d[2]*J,3,3)
slopes(X.nth(1),0,1)
for j in range(2,X.degree()+1):
    slopes(X.nth(j),0,0)
slopes(c19.xreplace(change),0,0)
slopes(c17.xreplace(change),0,1)
assert expand(lead(E.coeff_monomial(1),(3,1)).subs(prof))==0
assert expand(lead(P[17].coeff_monomial(q),(3,0)).subs(prof))==0
print('221: the only low-order q-linear residual after exact removals is 2*d2*(8*d11-d8*Y3).')
