"""Uniform H17/low-R5 bootstrap and low-q removals for tied poles."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-tied-low-r5.py').read_text())
def lower(expr, endpoints):
    for base,inc in monomials(expr):
        for ee,want in endpoints:
            assert base+ee*inc>=want,(base,inc,ee,want)
ends_e=[(0,0),(2,2)]
ends_N=[(0,3),(1,5),(2,5)]
ends_C=[(0,3),(Q(2,3),5),(2,5)]
ends_0=[(0,0),(2,0)]
for obj in (vT,Poly(Q17,m)):
    lower(obj.nth(0),ends_N)
    for jj in range(1,obj.degree()+1):
        lower(obj.nth(jj),ends_0)
for power,removed in [(1,-J/4),(0,0)]:
    Hq=P[17].coeff_monomial(q**power)
    hbase=expand((Hq-removed).xreplace({d[7]:d[4]*Y[3]/4,d[3]:3*Y[3]/8}))
    lower(hbase,ends_N)
# All corrections in m and d7-pY3/4 in the H17 lower rows have
# integral coefficients because the original polynomials do.
F0=E.coeff_monomial(1)
f19=F0.coeff(d[9])/2
F0=expand(F0-f19*B1)
f17=F0.coeff(d[7])/3
F0=expand((F0-f17*T17).xreplace(change))
assert not F0.has(d[7],d[9])
lower(f19.xreplace(change),ends_0)
lower(f17.xreplace(change),ends_e)
lower(c19.xreplace(change),ends_0)
lower(c17.xreplace(change),ends_e)
lower(c7.xreplace(change),ends_e)
for pp in (Poly(B,m),Poly(Z2,m),X,Poly(F0,m)):
    const=pp.nth(0)-(2*d[2]*J if pp is X else 0)
    lower(const,ends_C)
    lower(pp.nth(1),ends_e)
    for j0 in range(2,pp.degree()+1):
        lower(pp.nth(j0),ends_0)
print('223: exact low-R5/H17 bootstrap and all three low-q removals pass on 0<e<2.')
