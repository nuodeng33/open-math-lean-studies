"""Exact next-weight elimination also at strictly faster t-poles."""
from pathlib import Path
p=Path(__file__).with_name('outer-beta3-early-even-next-tie.py')
exec(p.read_text())
Xi0=expand(Xi-2*d[4]*(lam*m+delta))
assert not Xi0.has(d[4])
D=Poly(Xi0,m)
for J,cubic,initial in [(D,-Q(5,64),5),(R,Q(5,256),-Q(5,4))]:
    assert J.degree()==3 and J.coeff_monomial(m**2)==0 and J.coeff_monomial(m**3)==cubic
    const=expand(J.coeff_monomial(1)-initial*d[2]**3*Y[3])
    for exp,c in Poly(const,*xs).terms():
        if not c: continue
        w=wt(exp); n=exp[0]
        assert w>=3 and w+2*n>=9 and (w>3 or w+2*n>9)
    for exp,c in Poly(J.coeff_monomial(m),*xs).terms():
        if not c: continue
        w=wt(exp); n=exp[0]
        assert w>=0 and w+2*n>=6
print('211: Xi-2*d4*S and the corrected t residual have unique d2^3*Y3 leads for every 0<e<2 when v(m)>3.')
