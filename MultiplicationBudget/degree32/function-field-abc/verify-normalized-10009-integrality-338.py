import sys,json
from pathlib import Path
from fractions import Fraction as Q
from sympy import Poly,QQ,symbols,Rational
from itertools import combinations
p=10009
X=symbols('x')
D=json.loads(Path(sys.argv[1]).read_text())
Z,W=({(i,j):Q(c) for i,j,c in D[n]} for n in ('z','w'))
def md(c):
 c=Q(c)
 return c.numerator*pow(c.denominator,-1,p)%p
def poly(C):return Poly.from_dict({(i,):md(v) for i,v in C.items()},(X,),modulus=p)
def hull(points):
 def pt(P):
  h=[]
  for z in P:
   while len(h)>1:
    x,y=h[-2:]
    if (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])>0:break
    h.pop()
   h.append(z)
  return h
 P=sorted(points)
 return set(pt(P)[:-1]+pt(P[::-1])[:-1])
for F in (Z,W):
 assert all(md(F[t]) for t in hull(F))
def leading(F,i):
 top=max(q[i] for q in F)
 return poly({q[1-i]:v for q,v in F.items() if q[i]==top})
assert leading(Z,1).gcd(leading(W,1)).degree()==0
G=leading(Z,0).gcd(leading(W,0))
C=Poly(36*X**3+18*X**2-147*X+71,X,modulus=p)
B=Poly(3*X-2,X,modulus=p)
print('337 b pole gcd',G.monic().as_expr())
assert G.monic()==(B**2*C).monic()
assert C.gcd(C.diff()).degree()==0 and C.gcd(B).degree()==0
def initials(F,f):
 a,b=f.numerator,f.denominator
 d=max(a*i+b*j for i,j in F)
 T=[(i,j) for i,j in F if a*i+b*j==d]
 j0=min(i for i,j in T)
 return poly({(i-j0)//b:F[i,j] for i,j in T})
for f in (Q(3,2),Q(2)):
 g=initials(Z,f).gcd(initials(W,f))
 want=Poly(1 if f==Q(3,2) else 6*X+1,X,modulus=p)
 assert g.monic()==want.monic()
assert md(-Q(37,2187)) and md(-Q(9370805,167365651248))
assert md(-691200000) and md(Q(160000000,9)) and md(-1703936000000000000000000)
# At cubic roots, choose Z or W locally where its derivative is a unit.
gz=C.gcd(leading(Z,0).diff())
print('337 cubic gcd derivative Z',gz.as_expr())
if gz.degree()>0:assert C.gcd(leading(W,0).diff()).degree()==0
R=Poly(28911415556250000000000000*X**2-57051962264826000000000000*X+23053769897148000000000000,X,modulus=p)
assert C.gcd(R).degree()==0
print('337 all rational determinants and cubic remainder units at eligible pole centers')
