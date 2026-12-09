#!/usr/bin/env python3
from sympy import Matrix, Poly, QQ, Rational as Q, expand, rem, symbols
x,r,b,a,l,i=symbols('x r b a l i')
def P(f):return Poly(f,x)
D=P(x**12+x**8+r*x**4+b)
q,R=divmod(P(x**32),D)
V=(-P(a*x**10+l*x**6+i*x**2)*q).rem(D)
M=Matrix([V.nth(6)+2*a*R.nth(8),V.nth(10)]).jacobian((a,l,i))
nv=list(M[0,:].cross(M[1,:]))
P3=3*r**3-6*r**2+9*r-4
P6=12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7
B3=-r*r/2+2*r-Q(5,6)
B6=-Q(12,35)*r**5+Q(6,7)*r**4-Q(10,7)*r**3+Q(29,35)*r**2+Q(18,35)*r-Q(1,5)
for z,h in [(P3,B3),(P6,B6)]:
 assert all(rem(expand(e.subs(b,h)),z,r)==0 for e in nv)
 print('440 exact rank-loss center and all guard minors vanish over degree',Poly(z,r,domain=QQ).degree(),flush=True)
assert any(nv)
print('440 MF25_EXACT_ANGULAR_BASES_VERIFIED')
