from pathlib import Path
from sympy import Poly,QQ,symbols,Matrix
from itertools import combinations
import json
b,r=symbols('b r')
data=json.loads(Path('exact-low-matrix-364.json').read_text())
D={n:Poly.from_dict({(i,j):QQ(c) for i,j,c in L},(b,r),domain=QQ) for n,L in data.items()}
A,L=D['A'],D['L']
def sat(F):
 while not F.is_zero:
  g=F.gcd(A)
  if g.total_degree()==0:return F.primitive()[1]
  F=F.exquo(g)
 return F
U=[D[f'm{i}1']+3*A*D[f'm{i}3'] for i in range(4)]
W=[D[f'm{i}2'] for i in range(4)]
F=[D[f'm{i}0']-24*A*D[f'm{i}3']+80*A*D[f'src{i}'] for i in range(4)]
K=[]
for i,j,k in combinations(range(4),3):
 V=U[i]*(W[j]*F[k]-W[k]*F[j])-W[i]*(U[j]*F[k]-U[k]*F[j])+F[i]*(U[j]*W[k]-U[k]*W[j])
 K.append(sat(V))
X=sat(L+2*A)
print('365 original l=-2 fixed H shape',[(z.degree(b),z.degree(r)) for z in [X]+K],flush=True)
G=None
for Y in K:
 R=Poly(X.resultant(Y).as_expr(),r,domain=QQ)
 if R.is_zero:continue
 G=R if G is None else G.gcd(R)
 print('365 projection gcd',G.degree(),[(z.degree(),m) for z,m in G.factor_list()[1]],flush=True)
 if G.degree()==0:break
assert G is not None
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
 G0=cv(X)
 for row in K:G0=gcd(G0,cv(row))
 assert G0
 before=G0.degree()
 GD=cv(A)
 if not GD:continue
 while G0.degree()>0:
  L=gcd(G0,GD)
  if L.degree()==0:break
  G0,rem=G0.div(L)
  assert not rem
 print('365 exact rank-minor fiber',q.degree(),'before',before,'after saturation A',G0.degree(),flush=True)
 assert G0.degree()==0
