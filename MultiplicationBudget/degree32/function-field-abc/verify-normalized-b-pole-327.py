from pathlib import Path
from sympy import Poly,QQ,symbols,Rational
from math import comb
import json,sys
data=json.loads(Path(sys.argv[1]).read_text())
r=symbols('r')
C=Poly(36*r**3+18*r**2-147*r+71,r,domain=QQ)
def layer(name,k):
 D=max(i for i,j,c in data[name])
 return Poly.from_dict({(j,):QQ(c) for i,j,c in data[name] if i==D-k},(r,),domain=QQ)
Z,W=layer('z',0),layer('w',0)
Z1,W1=layer('z',1),layer('w',1)
test=(Z.diff()*W1-W.diff()*Z1).rem(C)
print('327 simple cubic tangent obstruction remainder',test.as_expr(),'gcd',C.gcd(test).as_expr())
print('327 simple one derivative gcd',C.gcd(Z.diff()).gcd(W.diff()).as_expr())
u0=Rational(2,3)
for n in ('z','w'):
 print('327 rational centre',n,[[layer(n,k).diff((r,h)).eval(u0) for h in range(4)] for k in range(3)])
testRat=(Z.diff((r,2)).eval(u0)*W1.eval(u0)-W.diff((r,2)).eval(u0)*Z1.eval(u0))
assert testRat!=0 and Z.diff((r,2)).eval(u0)!=0 and Z1.eval(u0)!=0
print('327 rational centre ruled out at weight v²~s; incompatible determinant', testRat)
from math import factorial
N=8
F={}
for name in ('z','w'):
 F[name]={(k,j):(layer(name,k).diff((r,j)).mul_ground(QQ(1,factorial(j)))).rem(C) for k in range(N+1) for j in range(N+1-k)}
zero=Poly(0,r,domain=QQ)
one=Poly(1,r,domain=QQ)
assert all(F[n][0,0].is_zero for n in F)
A,B=F['z'],F['w']
if C.gcd(A[0,1]).degree()>0:A,B=B,A
inv=A[0,1].invert(C)
def evaluate(F,x,n):
 p=[[one]+[zero]*n]
 for k in range(1,n+1):
  y=p[-1]
  p.append([sum((y[j]*x[i-j] for j in range(i+1)),zero).rem(C) for i in range(n+1)])
 return sum((v*p[h][n-d] for (d,h),v in F.items() if d+h<=n),zero).rem(C)
x=[zero]*(N+1)
for n in range(1,N+1):
 x[n]=(-evaluate(A,x,n)*inv).rem(C)
 assert evaluate(A,x,n).is_zero
 y=evaluate(B,x,n)
 print('327 cubic lift n',n,'coefficient',x[n].as_expr(),'other',y.as_expr())
 if not y.is_zero:
  assert C.gcd(y).degree()==0
  print('327 cubic centre excluded at depth',n)
  break
else:
 print('327 cubic centre unresolved')
