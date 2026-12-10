from pathlib import Path
import sys
from itertools import combinations
from sympy import *
b,r,i,l,JH0,critical_delta=symbols('b r i l JH0 critical_delta')
L=sympify(Path(sys.argv[1]).read_text(),locals=locals())
P=sympify(Path(sys.argv[2]).read_text(),locals=locals())
B=Matrix([z.subs({l:0,i:0}) for z in L[:2]]).row_join(Matrix(L[:2]).jacobian([l,i]))
a,c,e=B[0,:].cross(B[1,:]);S=2*a+c
Z=Poly(3*r**3-6*r**2+9*r-4,r,domain=QQ)
assert Z.is_irreducible
K=QQ.alg_field_from_poly(Z,alias='r0');r0=K.ext.as_expr()
def ev(f,x):return Poly(f.subs(r,r0),x,domain=K)
G=Poly(0,b,domain=K)
for p in P:
 G=G.gcd(ev(p,b))
 print('497 cubic b gcd degree',G.degree(),flush=True)
guards=ev(a*S,b)
if G.is_zero:raise ValueError('whole b line')
W=G
while True:
 d0=W.gcd(guards)
 if d0.degree()==0:break
 W=W.exquo(d0)
print('497 cubic b genuine rank2 after exact guard removal',W.as_expr(),flush=True)
# Exact Early-rank-loss center: force b=B3, i=0 and substitute delta=25/(3(l+2)).
B3=-r*r/2+2*r-Rational(5,6)
E=[]
for f in L[2:-1]:
 p=together(f.subs({b:B3,i:0,critical_delta:Rational(25,3)/(l+2)},simultaneous=True)).as_numer_denom()[0]
 E.append([ev(expand(p).coeff(JH0),l),ev(p.subs(JH0,0),l)])
R=Poly(0,l,domain=K)
for (a0,b0),(a1,b1) in combinations(E,2):
 R=R.gcd(a0*b1-a1*b0)
 print('497 cubic rankloss l gcd degree',R.degree(),flush=True)
if not R.is_zero:
 while True:
  d0=R.gcd(Poly(l+2,l,domain=K))
  if d0.degree()==0:break
  R=R.exquo(d0)
print('497 cubic rankloss true tie after guard removal',R.as_expr(),flush=True)

assert W.is_one and R.is_one
print("498 MF25_CRITICAL_TIED_GEOMETRIC_Q_POLES_CLOSED",flush=True)
