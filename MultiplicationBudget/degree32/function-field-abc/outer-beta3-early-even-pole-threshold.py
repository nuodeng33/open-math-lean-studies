"""Exact high-row checks for the slower-q threshold."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-faster-t-slower-q.py').read_text())
assert expand(P[17].coeff_monomial(q**3).xreplace(change)+8*m)==0
for j in (0,1):
    lead(P[17].coeff_monomial(q**j),(3,0))
lead(E.coeff_monomial(1),(3,1))
# Check the useful differences in terms of nonnegative slack x=gamma-(2-e)/2.
ee,xx=symbols('e x')
g=(2-ee)/2+xx
assert expand(3+ee+2*g-5)==2*xx
assert expand(3+2*ee+g-5)==3*ee/2+xx-1
assert expand(3+ee+3*g-5)==-ee/2+3*xx+1
print('219: high-row bounds support the slow-q threshold gamma >= (2-e)/2 for e > 2/3.')
