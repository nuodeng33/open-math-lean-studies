"""Exact odd degree-three reconstruction in the ordinary t17-loss chart."""
from pickle import load
import sympy as S
from sympy.polys.rings import ring
names,g,polys,V=load(open('/tmp/mf25-resonance-affine-t17-loss-19.pkl','rb'))
x=S.Symbol('x'); alpha=S.CRootOf(4*x**3-3*x**2+2*x-1,0)
K=S.QQ.algebraic_field(alpha); R,b=ring('b',K)
r=K.unit
pows=[K.one]
for _ in range(max(max(e[1] for e in p) for p in [g]+polys)):pows.append(pows[-1]*r)
def convert(P):
 d={}
 for e,v in P.items():
  assert all(i==0 for i in e[2:])
  z=K.convert(S.Rational(int(v.numerator),int(v.denominator)))*pows[e[1]]
  d[(e[0],)]=d.get((e[0],),K.zero)+z
 return R.from_dict(d)
pg=convert(g); f,h,j=map(convert,polys)
common=f.gcd(h).gcd(j).monic()
open_common=common
if not pg:open_common=R.one
while (a:=open_common.gcd(pg)).degree()>0:open_common=open_common.exquo(a)
print('exact degrees',f.degree(),h.degree(),j.degree(),'common degree',common.degree(),'after guard',open_common.degree(),flush=True)
print('common',common.as_expr(),flush=True)
assert open_common.degree()==0
_,_,fr,qu=load(open('/tmp/mf25-resonance-affine-t17-cubic-Jfree.pkl','rb'))
def jconv(P):
 return convert({(e[2],e[1],0,0,0,0,0):v for e,v in P.items()})
f0=jconv(fr).monic()
G,parts=f0.factor_list()
print('J-free cubic factor degrees',[(d.degree(),e) for d,e in parts],flush=True)
print('J-free cubic coefficients',f0.as_expr(),flush=True)
print('J-free q-slope common degree',f0.gcd(jconv(qu)).degree(),flush=True)
D=f0[(1,)]**2-4*f0[(0,)]
norm=S.resultant(4*x**3-3*x**2+2*x-1,S.Poly.from_list([S.Rational(v.numerator,v.denominator) for v in D.to_list()],x).as_expr(),x) / 4**(len(D.to_list())-1)
assert norm.is_Rational and not S.sqrt(norm).is_Rational
print('norm of J-free discriminant is nonsquare:',norm,flush=True)
