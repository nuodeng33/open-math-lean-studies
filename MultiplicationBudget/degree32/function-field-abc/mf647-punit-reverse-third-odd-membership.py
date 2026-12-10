from pathlib import Path
from sympy import sympify,expand,factor,groebner,QQ
p0=Path(__file__).resolve().parent
f=p0/'mf517-double-early-geometric-poles.py'
__file__=str(f)
code=f.read_text()
exec(code[:code.index('for key,reg in regs:\n    for label')])
E=[Zooo.nth(j)+coef*v for j,coef in zip((11,7,3),Bv)]
F=[expand(sympify(a).subs({p:1,h:1})) for a in lo_lt+E]

from sympy.polys.rings import ring as polynomial_ring,PolyElement
import sympy.polys.groebnertools as GB
HH=sum(c*q**j*t**u for (m,(j,u)),c in tables['lt'].items() if m==18)
assert expand(HH.subs({p:1,h:0,k:1}))==-3
print('p-unit bounded reversed h=0 case impossible from actual high18',flush=True)
ring,*vv=polynomial_ring((b,r,v,k),QQ,order='lex')
initial=[ring.from_expr(z) for z in F]
one=ring.one
zero=ring.zero
marked=set(initial+[zero])
counts=dict(rem=0,spoly=0,monic=0)
o_rem, o_monic, o_spoly=PolyElement.rem,PolyElement.monic,GB.spoly
def ensure(p):
    assert p in marked,('unverified expression',len(p))
def mark(p):
    marked.add(p)
    return p
def checked_rem(p,ds):
    ensure(p)
    for d in ds:ensure(d)
    r=o_rem(p,ds)
    if not r: return zero # zero needs no ideal proof and cannot introduce a relation
    qs,r2=p.div(ds)
    assert r==r2 and p==r+sum((q*d for q,d in zip(qs,ds)),zero)
    counts['rem']+=1
    return mark(r)
def checked_monic(p):
    ensure(p)
    v=o_monic(p)
    assert v*p.LC==p
    counts['monic']+=1
    return mark(v)
def checked_spoly(p,q,R):
    ensure(p);ensure(q)
    d=R.monomial_lcm(p.LM,q.LM)
    a=R.monomial_div(d,p.LM)
    b=R.monomial_div(d,q.LM)
    v=o_spoly(p,q,R)
    assert v==p.mul_monom(a)-q.mul_monom(b)
    counts['spoly']+=1
    return mark(v)
PolyElement.rem=checked_rem
PolyElement.monic=checked_monic
GB.spoly=checked_spoly
try:
    basis=GB._buchberger(initial,ring)
finally:
    PolyElement.rem=o_rem
    PolyElement.monic=o_monic
    GB.spoly=o_spoly
for b in basis:ensure(b)

assert one in basis
print('exact tracked generation of 1 in reversed p-unit ideal',counts,flush=True)
print('MF25_BOUNDED_P_UNIT_STRICT_REVERSE_NO_POSITIONS_647_OK',flush=True)
