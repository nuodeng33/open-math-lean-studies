from pickle import load
from sympy import QQ,Poly,symbols,CRootOf
D=load(open('/tmp/mf25-ordinary-t-pole-linear.pkl','rb'))
r,b=symbols('r b');C=4*r**3-3*r**2+2*r-1;Cp=Poly(C,r,domain=QQ)
a=CRootOf(C,r,0);K=QQ.algebraic_field(a)
def coeff(vals):
 z=Poly.from_dict({(j,):v for j,v in vals.items()},r,domain=QQ).rem(Cp)
 return QQ(str(z.as_expr())) if Cp.degree()==1 else K(z.all_coeffs())
def ev(d):
 F={}
 for e,c in d.items():
  assert not any(e[i]for i in range(2,len(e)))
  F.setdefault(e[0],{})[e[1]]=QQ(str(c))
 return Poly.from_dict({(i,):coeff(vals)for i,vals in F.items()},b,domain=K)
for d in [r+16,3*r**3-6*r**2+9*r-4,4*r**3-3*r**2+2*r-1]:
 Cp=Poly(d,r,domain=QQ)
 K=QQ if Cp.degree()==1 else QQ.algebraic_field(CRootOf(d,r,0))
 A0,B0=map(ev,D[17][:2]);H=A0.gcd(B0).monic()
 print(d,'b gcd',H.as_expr(),flush=True)
