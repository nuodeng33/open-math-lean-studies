from pathlib import Path
import sys
from itertools import combinations
from sympy import *
from functools import reduce
b,r,i,l,JH0,critical_delta=symbols('b r i l JH0 critical_delta')
L=sympify(Path(sys.argv[1]).read_text(),locals=locals())
B=Matrix([z.subs({l:0,i:0}) for z in L[:2]]).row_join(Matrix(L[:2]).jacobian([l,i]))
assert all(expand(x-y)==0 for x,y in zip(B*Matrix([1,l,i]),L[:2]))
a,c,e=B[0,:].cross(B[1,:]);S=2*a+c
F=QQ.old_poly_ring(b,r)
M=[F.from_sympy(x) for x in [a,c,e,S]];A,C,E,S=M
T=F.from_sympy(Rational(25,3))
n=[]
for g in L[2:-1]:
 Q=Poly(g,l,i,critical_delta,JH0)
 da=max((u+v-w for (u,v,w,j),k in Q.terms()))
 ds=max(w for (u,v,w,j),k in Q.terms())
 W=[F.zero,F.zero]
 for (u,v,w,j),k in Q.terms():
  # delta = (25/3)*A/S, and a=1.
  W[j]+=F.from_sympy(k)*C**u*E**v*T**w*A**(da-u-v+w)*S**(ds-w)
 G=F.gcd(W[0],W[1])
 D=F.gcd(G,A*S)
 while D!=F.one:
  W=[F.exquo(u,D) for u in W]
  G=F.gcd(W[0],W[1]);D=F.gcd(G,A*S)
 n.append(W)
 print('495 row cleared', [Poly(F.to_sympy(z),b,r).total_degree() for z in W],flush=True)
m=[]
for x,y in combinations(n,2):
 P=x[0]*y[1]-x[1]*y[0]
 if not P:continue
 V=F.gcd(P,A*S)
 while V!=F.one:
  P=F.exquo(P,V);V=F.gcd(P,A*S)
 m.append(Poly(F.to_sympy(P),b,r))
 print('495 saturated minor',m[-1].total_degree(),len(m[-1].terms()),flush=True)
out=reduce(lambda x,y:x.gcd(y),m)
assert out.total_degree()==0
assert [f.total_degree() for f in m]==[21,20,20,24,24,23]
print('495 joint gcd',out.as_expr(),flush=True)
Path(sys.argv[2]).write_text(repr([p.as_expr() for p in m]))
