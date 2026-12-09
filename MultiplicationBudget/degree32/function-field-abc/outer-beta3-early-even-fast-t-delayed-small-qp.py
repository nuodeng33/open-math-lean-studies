"""Exact endpoint completion of the delayed q,p exclusion."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-t-small-q.py').read_text())
assert E.degree(q)<=3
for power in range(4):
    for ex,cc in Poly(E.coeff_monomial(q**power),*wb).terms():
        if not cc:
            continue
        base=sum(z[0]*n for z,n in zip(wb.values(),ex))
        inc=2*power+sum(z[1]*n for z,n in zip(wb.values(),ex))
        assert base>=3 and base+2*inc>=9
assert Q(3,4)*5-Q(5,4)==Q(5,2)
print('243: delayed q,p leave a unique t-leading term for all 0 < e < 2.')
