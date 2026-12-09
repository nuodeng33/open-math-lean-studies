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
for cc,bb in Cs[-1:]:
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
 def tr(z):
    while z and not z[-1]:z.pop()
    return z
 P=[F.convert(q.as_expr()) for q in lead['z'][1]]
 Q=[F.convert(q.as_expr()) for q in lead['w'][1]]
 while Q:
    tr(P);tr(Q)
    if not Q:break
    a0=F.one/Q[-1]
    while len(P)>=len(Q):
       c=P[-1]*a0; i=len(P)-len(Q)
       for j in range(len(Q)):P[i+j]-=c*Q[j]
       tr(P)
    P,Q=Q,P
 g=[z/P[-1] for z in P]
 print('352 exact sextic tangent gcd',list(map(str,g)),flush=True)
 assert len(g)==3 and g[1]*g[1]==4*g[0]
 lam=-g[1]/2
 jets={}
 for name in ('z','w'):
    k0=lead[name][0]
    # coefficient of v^k x^j after substitution b-b0=(lam+x)v
    terms=[(i,j,F.convert(QQ(c))) for i,j,c in dd[name]]
    arr=[]
    for k in range(k0,k0+5):
       c=[sum((val*comb(i,l)*comb(j,k-l)*B[i-l]*R[j-k+l] for i,j,val in terms if i>=l and j>=k-l),F.zero) for l in range(k+1)]
       out=[sum((c[i]*comb(i,j)*lam**(i-j) for i in range(j,len(c))),F.zero) for j in range(len(c))]
       arr.append([str(a) for a in out])
       print('352 jet',name,k-k0,'first x exponent',next((j for j,a in enumerate(out) if a),None),flush=True)
    jets[name]=arr
 Path('normalized-sextic-jets-rebuilt-355.json').write_text(json.dumps({'lambda':str(lam), 'jets':jets}))
