from pathlib import Path
import json
from sympy import Poly, Rational, QQ, symbols
from sympy.polys.galoistools import gf_pow_mod,gf_gcd,gf_sub
from sympy.polys.domains import ZZ
r,b=symbols('r b')
data=json.loads(Path(__file__).with_suffix('.json').read_text())
def strip(polys,guard):
    z,w,h=polys
    d=z.gcd(w).gcd(h).monic()
    while (c:=d.gcd(guard)).degree()>0:d=d.exquo(c)
    return d
def build(at,x):
    return {k:Poly.from_list([Rational(t) for t in v],x,domain=QQ) for k,v in data[at].items()}
q=Poly(54*r**4+261*r**3-489*r**2+135*r+31,r,domain=QQ)
for at,x,expected in [('b-infinity',r,q.monic()**2),('r-infinity',b,Poly(1,b,domain=QQ))]:
    C=build(at,x)
    got=strip([C[s] for s in ('z','w','h17')],C['guard'])
    assert got==C['openGCD']==expected
# Rabin for a quartic: check X^(11^4)-X=0 and gcd with X^(11^2)-X=1.
f=[int(t)%11 for t in q.all_coeffs()]
x=[1,0]
assert gf_sub(gf_pow_mod(x,11**4,f,11,ZZ),x,11,ZZ)==[]
assert gf_gcd(f,gf_sub(gf_pow_mod(x,11**2,f,11,ZZ),x,11,ZZ),11,ZZ)==[1]
print('288 certified exact boundary: primitive irreducible quartic, square multiplicity; opposite axis empty')
