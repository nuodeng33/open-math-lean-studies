"""Exact cubic class-one rank loss: feed original first high rows."""
import sympy as S
from pickle import load
src,lo,hi=load(open('/tmp/mf25-resonance-first-rank-degenerate-high.pkl','rb'))
Q=S.symbols(' '.join(src));q,t,p,r,b,h,k,J0,s,z,U,G=Q
from functools import reduce
from operator import mul
f=3*r**3-6*r**2+9*r-4
b3=-r**2/2+2*r-S.Rational(5,6)
L=S.QQ.frac_field(q,t,h,k,s,z,U)
def red(f0):return S.rem(S.expand(f0),f,r,domain=L).expand()
D=-r*r-2*r+S.Rational(7,3)
V=r*r/2-2*r/3+S.Rational(1,6)
J=-S.invert(D,f,r)*V
def expr(P):
 z0=sum((S.Rational(int(a.numerator),int(a.denominator))*reduce(mul,[x**v for x,v in zip(Q,j)],S.Integer(1)) for j,a in P.items()),S.Integer(0))
 return red(z0.subs({p:1,b:b3,J0:J*U,G:0}))
l=list(map(expr,lo));a=list(map(expr,hi))
print('low',l,flush=True)
q0=l[0].coeff(z)
e=red(-S.invert(q0,f,r)*l[0].coeff(s))
assert all(red(x.subs(z,e*s))==0 for x in l)
for n,w in zip((23,19,17,15),a):
 t0=red(w.subs(z,e*s))
 print('high',n,t0,flush=True)
 if n==23:
  j=red(t0.coeff(s))
  assert j and j.degree(q) if hasattr(j,'degree') else S.degree(j,q)==1
force=red(a[3].subs({q:S.Rational(3,5),t:S.Rational(1,5),z:0})).coeff(s)
assert force==18*r/5-S.Rational(328,125)
assert S.gcd(f,force,r)==1
print('s nonzero would force q=3/5,t=1/5, inconsistent:',force,flush=True)
