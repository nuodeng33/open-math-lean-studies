"""Extend the original R11 obstruction off the strong-q ridge."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q-high-e.py').read_text())
strict_endpoints(uT.nth(0)+Q(3,8)*d[2]**2*Y[3],0,Q(2,3),lambda ee:3+2*ee)
strict_endpoints(V.nth(0)-Q(9,2)*d[2]**3*Y[3],0,Q(2,3),lambda ee:3+3*ee)
lower(V.nth(1),ends_e)
for jj in range(2,V.degree()+1):
    lower(V.nth(jj),ends_0)
assert V.nth(0).has(d[2]) and expand((raw.coeff(K7)-(-6*d[2]+2*Y[2])))==0
print('236: the exact K7/K9 remainders allow the low R11 contradiction for medium faster-q poles.')
