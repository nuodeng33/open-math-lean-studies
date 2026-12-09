from pickle import load
from sympy import QQ,Poly,symbols,CRootOf
from flint import fmpq_mpoly_ctx
ns,G,O=load(open('/tmp/mf25-ordinary-t-pole-scout.pkl','rb'))
D=load(open('/tmp/mf25-ordinary-t-pole-linear.pkl','rb'))
r,b=symbols('r b')
def ev(d,K):
 F={}
 for e,c in d.items():
  assert not any(e[i]for i in range(2,len(e)))
  F.setdefault(e[0],{})[e[1]]=QQ(str(c))
 return Poly.from_dict({(i,):K(Poly.from_dict({(j,):v for j,v in vals.items()},r,domain=QQ).rem(Poly(C,r,domain=QQ)).all_coeffs())for i,vals in F.items()},b,domain=K)
C=4*r**3-3*r**2+2*r-1
a=CRootOf(C,r,0);K=QQ.algebraic_field(a)
for n,(l,m,p,q,guard) in D.items():
 P,Q,B=map(lambda z:ev(z,K),(p,q,guard))
 H=P.gcd(Q).monic()
 print(n,'cubic b-gcd',H.as_expr(),'guard remainder',B.rem(H).as_expr(),flush=True)
 assert H.degree()==0 or B.rem(H).is_zero
