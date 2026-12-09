from pathlib import Path
from sympy import Poly,QQ,symbols
from itertools import combinations
import json
b,r=symbols('b r')
data=json.loads(Path('exact-low-matrix-364.json').read_text())
D={n:Poly.from_dict({(i,j):QQ(c) for i,j,c in L},(b,r),domain=QQ) for n,L in data.items()}
A,L=D['A'],D['L']
guard=A*(L+2*A)
def sat(F):
 while not F.is_zero:
  g=F.gcd(guard)
  if g.total_degree()==0:return F.primitive()[1]
  F=F.exquo(g)
 return F
J=[D[f'm{i}2'] for i in range(4)]
F=[D[f'm{i}0']-2*D[f'm{i}1']+(3*L-24*A)*D[f'm{i}3']+80*A*D[f'src{i}'] for i in range(4)]
K=[sat(J[i]*F[j]-J[j]*F[i]) for i,j in combinations(range(4),2)]
print('361 direct rank minors',[(z.degree(b),z.degree(r)) for z in K],flush=True)
K=[z for z in K if not z.is_zero]
G=None
for X,Y in combinations(sorted(K,key=lambda z:z.total_degree()),2):
 R=Poly(X.resultant(Y).as_expr(),r,domain=QQ)
 if R.is_zero:continue
 G=R if G is None else G.gcd(R)
 for q,m in G.factor_list()[1]:
  pass
 print('361 direct exact projection remaining',G.degree(),[(z.degree(),m) for z,m in G.factor_list()[1]],flush=True)
 if G.degree()==0:break
assert G is not None
assert G.degree()==9
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
for q,e in G.factor_list()[1]:
 U=FiniteExtension(q); R,x=ring('x',U)
 def cv(F):
  C={}
  for (i,j),c in F.terms():C.setdefault(i,{})[(j,)]=c
  return R.from_dict({(i,):U.convert(Poly.from_dict(c,(r,),domain=QQ).rem(q).as_expr()) for i,c in C.items()})
 def gcd(a,b):
  while b:
   g=U.one/b.LC
   while a and a.degree()>=b.degree():
    a-=b*x**(a.degree()-b.degree())*(a.LC*g)
   a,b=b,a
  return a*(U.one/a.LC) if a else a
 G0=R.zero
 for row in K:G0=gcd(G0,cv(row))
 assert G0
 before=G0.degree()
 GD=cv(guard)
 if not GD:continue
 while G0.degree()>0:
  L=gcd(G0,GD)
  if L.degree()==0:break
  G0,rem=G0.div(L)
  assert not rem
 print('363 exact rank-minor fiber',q.degree(),'before',before,'after guard saturation',G0.degree(),flush=True)
 assert G0.degree()==0
print('363 DIRECT_ORIGINAL_H_PINNED_NO_DETERMINANT_ASSUMPTION_EXCLUDED',flush=True)
