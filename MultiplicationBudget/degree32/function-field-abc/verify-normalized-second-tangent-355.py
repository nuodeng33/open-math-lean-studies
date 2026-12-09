import json
from pathlib import Path
from sympy import Poly,QQ,symbols,sympify
from sympy.polys.agca.extensions import FiniteExtension
p=10009
r=symbols('r')
C=Poly(12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7,r,domain=QQ)
A=json.loads(Path('normalized-sextic-jets-355.json').read_text())['jets']
def tr(z):
 while z and not z[-1]:z.pop()
 return z
for q in [C]+[q for q,e in Poly(C.as_expr(),r,modulus=p).factor_list()[1]]:
 D=FiniteExtension(q)
 def cv(a):
  f=Poly(sympify(a),r,domain=QQ)
  if q.domain!=QQ:f=Poly.from_dict({i:int(c.p)*pow(int(c.q),-1,p)%p for i,c in f.terms()},(r,),modulus=p)
  return D.convert(f.rem(q).as_expr())
 u,v=([cv(A[n][k-h][h]) for h in range(k+1)] for n,k in [('z',2),('w',4)])
 assert all(cv(c)==D.zero for n,k in [('z',2),('w',4)] for a,row in enumerate(A[n]) for b,c in enumerate(row) if a+b<k)
 rinf=not u[-1] and not v[-1]
 assert tr(u) and tr(v)
 while v:
  a=D.one/v[-1]
  while len(u)>=len(v):
   c=u[-1]*a;j=len(u)-len(v)
   for k,t in enumerate(v):u[j+k]-=c*t
   tr(u)
  u,v=v,u
 u=[z/u[-1] for z in u]
 assert not rinf and len(u)==1
 print('354 second tangent',q.domain,q.degree(),'infinity',rinf,'gcd',list(map(str,u)),flush=True)
