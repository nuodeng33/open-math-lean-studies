from pathlib import Path
from sympy import symbols, Poly, QQ
import json
b,r=symbols('b r')
data=json.loads(Path('a0-regular-residuals-376.json').read_text())
F={n:Poly.from_dict({(i,j):QQ(c) for i,j,c in L},(b,r),domain=QQ) for n,L in data.items()}
ab=Poly(F['A'].as_expr(),b,domain=QQ.poly_ring(r))
assert ab.degree()==2
def subtype(names):
 G=None
 for name in names:
  U=Poly(F[name].as_expr(),b,domain=QQ.poly_ring(r))
  R=U.prem(ab)
  assert R.degree()<2
  if R.is_zero:continue
  Q=Poly(ab.resultant(R),r,domain=QQ)
  if Q.is_zero:continue
  G=Q if G is None else G.gcd(Q)
  print('374',name,'projection remaining',G.degree(),'factors',[(g.degree(),j) for g,j in G.factor_list()[1]],flush=True)
  if G.degree()==0:break
 assert G is not None
 return G
for target,names in [('reg',('Z','W')),('rank',('D','Nh','Nk','Nj','Nv'))]:
 G=subtype(names)
 Path('a0-'+target+'-projection-rebuilt-376.json').write_text(json.dumps([str(v) for v in G.all_coeffs()]))
