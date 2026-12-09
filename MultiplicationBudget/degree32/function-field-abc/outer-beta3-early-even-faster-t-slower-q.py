"""Re-use the exact removals with the corrected faster-t profile."""
from pathlib import Path
p=Path(__file__).with_name('outer-beta3-early-even-tied-critical-slower.py')
exec(p.read_text())
# The faster-t profile has l=v=0 in addition to the common p0, k=0, h=3U/8,
# rU=8J0. In particular all the initial cancellations used in 216 persist.
fast_t={d[4]:0,d[6]:0,d[7]:0,d[9]:0,d[3]:3*Y[3]/8,d[11]:Y[3]*d[8]/8}
checks=[
    (A0,(3,1)),
    (P[17].coeff_monomial(q*q),(3,0)),
    (E.coeff_monomial(q),(3,1)),
    (E.coeff_monomial(q*q),(3,1)),
]
for expr,w in checks:
    assert expand(lead(expr,w).subs(fast_t))==0
print('217: the A0, H17 q², and R q and q² initial cancellations hold on the corrected faster-t profile.')
