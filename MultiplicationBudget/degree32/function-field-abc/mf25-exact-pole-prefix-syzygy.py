"""Exact raw coefficients: high15 t*q slope vs high23 q slope."""
from sympy import symbols,Poly,expand,factor
q,t=symbols('q t')
d={0:1,1:0}
ds=symbols('d2:13')
d.update({i:x for i,x in enumerate(ds,2)})
ys0=symbols('y2:13')
Y={i:v for i,v in enumerate(ys0,2)};Y.update({0:1,1:0})
C={0:1,1:0};P={0:1,1:0}
def coef(s):
 return expand(sum((x*y*P.get(s-a-b,0) for a,x in d.items() for b,y in C.items() if s-a-b>=0),0))
for s in range(2,13):
 if s in (8,10,11,12):
  if s==8:C[s]=t
  P[s]=Y[s]-coef(s)
 else:
  dd=d[s]-2*q*C.get(s-4,0)
  if s<=7:C[s]=Y[s]-coef(s)-dd
  P[s]=dd
D7exact=(Y[5]-6*d[2]*d[3]+3*d[3]*Y[2]+3*d[2]*Y[3]-2*Y[2]*Y[3])/3
H23=Poly(coef(9),q,t);H15=Poly(coef(17),q,t);H17=Poly(coef(15),q,t)
A1=H23.coeff_monomial(q);B1=H15.coeff_monomial(t*q)
for name,v in [('A1',A1),('B1',B1),('exact sum with prefix',factor((A1+B1).subs(d[5],D7exact))),('B0+A0',factor((H15.coeff_monomial(t)+H23.coeff_monomial(1)-Y[9]).subs(d[5],D7exact))),('high15 q3',factor(H15.coeff_monomial(q**3).subs(d[5],D7exact))),('high17 q3',factor(H17.coeff_monomial(q**3))),('high17 t slope',factor(H17.coeff_monomial(t)))]:print(name,v,flush=True)
