from sympy import Poly, QQ, symbols
from sympy.polys.agca.extensions import FiniteExtension
from math import comb
from pathlib import Path
from fractions import Fraction
import json
x,r,u=symbols('x r u')
dd=json.loads(Path('normalized-residuals-323.json').read_text())
p=10009
Cs=[(3*r**3-6*r**2+9*r-4, -r**2/2+2*r-QQ(5,6)),
(12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7, -12*r**5/35+6*r**4/7-10*r**3/7+29*r**2/35+18*r/35-QQ(1,5))]
def reduce(f,q):
 rr=Poly(q,r,domain=QQ)
 def af(t):
  g=Poly(t,r,domain=QQ)
  return g.rem(rr)
 return af(f)
for cc,bb in Cs:
 C=Poly(cc,r,domain=QQ)
 F=FiniteExtension(C)
 b0=F.convert(Poly(bb,r,domain=QQ).as_expr()); r0=F.generator
 B=[b0**j for j in range(35)]
 R=[r0**j for j in range(73)]
 lead={}
 for name in ('z','w'):
  terms=[(i,j,F.convert(QQ(c))) for i,j,c in dd[name]]
  for k in range(14):
   co=[sum((c*comb(i,l)*comb(j,k-l)*B[i-l]*R[j-k+l] for i,j,c in terms if i>=l and j>=k-l),F.zero) for l in range(k+1)]
   if any(co):
    lead[name]=(k,[Poly(str(c),r,domain=QQ) for c in co])
    print('350 order',C.degree(),name,k,flush=True)
    break
 for q,e in Poly(C.as_expr(),r,modulus=p).factor_list()[1]:
  D=FiniteExtension(q)
  def cv(g):
   g=Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,p)%p for i,c in g.terms()},(r,),modulus=p)
   return D.convert(g.rem(q).as_expr())
  k,P=lead['z'];l,Q=lead['w']
  a,b=[cv(z) for z in P],[cv(z) for z in Q]
  rinf=not a[-1] and not b[-1]
  def trim(z):
   while z and not z[-1]:z.pop()
   return z
  assert trim(a) and trim(b)
  while b:
   t=D.one/b[-1]
   while len(a)>=len(b):
    n=len(a)-len(b);c=a[-1]*t
    for j in range(len(b)):a[n+j]=a[n+j]-c*b[j]
    trim(a)
   a,b=b,a
  a=[v/a[-1] for v in a]
  if C.degree()==3: assert not rinf and len(a)==1
  print('350 residue degree',q.degree(),'infinity direction',rinf,'finite tangent gcd',[str(v) for v in a],flush=True)
