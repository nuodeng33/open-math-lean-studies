from pathlib import Path
from sympy import symbols, Poly, QQ
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
import json
b,r=symbols('b r')
data=json.loads(Path('a0-regular-residuals-376.json').read_text())
F={n:Poly.from_dict({(i,j):QQ(c) for i,j,c in L},(b,r),domain=QQ) for n,L in data.items()}
for target,names,guard in [('reg',('A','Z','W'),F['L']*F['D']),('rank',('A','D','Nh','Nk','Nj','Nv'),F['L'])]:
 G=Poly.from_list([QQ(c) for c in json.loads(Path('a0-'+target+'-projection-376.json').read_text())],r,domain=QQ)
 # Prem removes powers of the b-leading coefficient 12(r+1); inspect r=-1 regardless.
 G=G*Poly(r+1,r,domain=QQ)
 for q,e in G.factor_list()[1]:
  print('375',target,'r degree',q.degree(),'polynomial',q.as_expr(),flush=True)
  if q.degree()%2==0:continue
  U=FiniteExtension(q); R,x=ring('x',U)
  def cv(P):
   C={}
   for (i,j),u in P.terms():C.setdefault(i,{})[(j,)]=u
   return R.from_dict({(i,):U.convert(Poly.from_dict(c,(r,),domain=QQ).rem(q).as_expr()) for i,c in C.items()})
  def gcd(a,b):
   while b:
    g=U.one/b.LC
    while a and a.degree()>=b.degree():
     a-=b*x**(a.degree()-b.degree())*(a.LC*g)
    a,b=b,a
   return a*(U.one/a.LC) if a else a
  H=R.zero
  for name in names:H=gcd(H,cv(F[name]))
  assert H
  before=H.degree(); GD=cv(guard)
  if not GD:
   print('375 entire fiber guard-zero',flush=True)
   continue
  while H.degree()>0:
   D=gcd(H,GD)
   if D.degree()==0:break
   H,rem=H.div(D); assert not rem
  print('375',target,'degree',q.degree(),'before',before,'after',H.degree(),flush=True)
  assert H.degree()==0
