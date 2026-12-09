from pickle import load
from sympy import QQ,Poly,symbols,CRootOf
ns,D=load(open('/tmp/mf25-generic-lost-ts-double-odd.pkl','rb'))
r,b=symbols('r b');C=4*r**3-3*r**2+2*r-1;Cp=Poly(C,r,domain=QQ)
a=CRootOf(C,r,0);K=QQ.algebraic_field(a)
def ev(d):
 F={}
 for e,c in d.items():
  assert not any(e[i]for i in range(2,len(e)))
  F.setdefault(e[0],{})[e[1]]=QQ(str(c))
 return Poly.from_dict({(i,):K(Poly.from_dict({(j,):v for j,v in vals.items()},r,domain=QQ).rem(Cp).all_coeffs())for i,vals in F.items()},b,domain=K)
for n,(PP,guard,_z) in D.items():
 P=list(map(ev,PP));B=ev(guard)
 G=P[0]
 for Q in P[1:]:G=G.gcd(Q)
 print(n,'joint b-gcd',G.monic().as_expr(),'guard quotient remainder',B.rem(G).as_expr(),flush=True)
 assert G.degree()==0 or B.rem(G).is_zero
