from pathlib import Path
import sys
from itertools import combinations
from functools import reduce
from sympy import *
b,r,i,JH0,KH0=symbols('b r i JH0 KH0')
L=sympify(Path(sys.argv[1]).read_text(),locals=locals())
I=solve(L[1],i)[0];num,den=cancel(I).as_numer_denom();h=Poly(den,b,r,domain=QQ)
assert cancel(I-num/den)==0
def sat(f):
 f=Poly(f,b,r,domain=QQ)
 if f.is_zero:return f
 while True:
  d=f.gcd(h)
  if d.total_degree()==0:return f
  f=f.exquo(d)
f=sat(cancel(L[0].subs(i,I)).as_numer_denom()[0]);G=Poly(0,r,domain=QQ)
print('501 curve',f.as_expr(),flush=True)
MM=Matrix([expand(g.subs(i,I).together().as_numer_denom()[0]) for g in L[2:]])
A=MM.jacobian((KH0,JH0)).row_join(MM.subs({KH0:0,JH0:0}))
assert all(expand(g-w)==0 for g,w in zip(MM,A*Matrix([KH0,JH0,1])))
minors=[]
for ind in combinations(range(4),3):
 P=sat(A[list(ind),:].det(method='domain-ge'))
 minors.append(P)
 d=Poly(resultant(f.as_expr(),P.as_expr(),b),r,domain=QQ)
 G=G.gcd(d)
 print('501 minor resultants',P.total_degree(),d.degree(),'joint',G.degree(),flush=True)
print('501 strict qcube r projection factors',G.factor_list(),flush=True)

v=r**2+2*r-Rational(7,3)
w=r**2-Rational(2,3)*r+Rational(1,3)
factors=G.monic().factor_list()[1]
assert sorted((q.degree(),e) for q,e in factors)==[(2,1),(2,4),(14,1)]
assert G.rem(Poly(v**4*w,r,domain=QQ)).is_zero
for z in [v,w]:assert Poly(z,r,domain=QQ).is_irreducible
z=next(q for q,e in factors if q.degree()==14).clear_denoms(convert=True)[1].primitive()[1]
M=z.set_modulus(13)
assert M.degree()==14 and M.is_irreducible
assert cancel(num.subs(b,3*r-2)+3*v)==0
print('502 MF25_STRICT_LOW_GEOMETRIC_Q_DOMINANT_CLOSED',flush=True)
