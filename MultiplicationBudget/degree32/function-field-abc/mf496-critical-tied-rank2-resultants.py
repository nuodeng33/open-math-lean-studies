from pathlib import Path
import sys
from sympy import *
b,r=symbols('b r')
L=sympify(Path(sys.argv[1]).read_text(),locals=locals())
Q=[Poly(f,b,r,domain=QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr() for f in L]
A=Q[0];G=Poly(0,r,domain=QQ)
for u in Q[1:]:
 z=Poly(resultant(A,u,b),r,domain=QQ).monic()
 assert not z.is_zero
 G=G.gcd(z)
 print('496 projection resultant',z.degree(),'joint',G.degree(),flush=True)
print('496 exact resultant gcd',G.factor_list(),flush=True)

u=r**2+2*r-Rational(7,3)
v=(3*r**3-6*r**2+9*r-4)/3
w=(12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7)/12
assert G==Poly(u**3*v**16*w**16,r,domain=QQ)
assert Poly(u,r,domain=QQ).is_irreducible
for P in [3*v,12*w]:
 P=Poly(P,r,domain=ZZ)
 M=P.set_modulus(13)
 assert M.degree()==P.degree() and M.is_irreducible
print('498 only possible odd r projection is the irreducible cubic',flush=True)
