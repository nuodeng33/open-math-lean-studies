"""Frozen degree-27 forcing dominates both cubic j and translated even slots."""
from pathlib import Path
from itertools import combinations
from flint import fmpq_poly,fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
Z0=(x**27).rem(d)
A=[[m[k][3],m[k][4],-(coef(Z0,n)- (C8 if n==3 else K.zero))] for k,n in zip((2,3,4),(11,7,3))]
def det(A):
 return A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
F0=det(A)
if pzero:
 print('p=0 compatibility determinant',F0,flush=True)
else:
 # Pole tests further restrict the same original b,r.
 R=fmpq_mpoly_ctx.get(('b','r'))
 def cv(z):return R.from_dict({k:fmpq(int(c.numerator),int(c.denominator)) for k,c in z.items()})
 print('p=1 compatibility determinant factors',cv(F0.numer).factor(),flush=True)
 guard=cv(detW.numer)
 def sat(f):
  if not f:return f
  while (g:=f.gcd(guard)).total_degree()>0:f=f//g
  return f
 def case(name,h0,u0):
  B=[row[2]-u0*row[0] for row in A]
  rows=[sat(cv(h0.numer)),sat(cv(F0.numer))]
  for i,j in combinations(range(3),2):
   d=A[i][1]*B[j]-A[j][1]*B[i]
   if d:rows.append(sat(cv(d.numer)))
  g=fmpq_poly()
  for x,y in combinations(rows,2):
   d=x.resultant(y,'b')
   if not d:continue
   v=[0]*(int(d.degrees()[1])+1)
   for (_,j),z in d.to_dict().items():v[int(j)]=z
   g=g.gcd(fmpq_poly(v))
   if g.degree()==0:break
  print(name,'exact r factors',[(f.degree(),m) for f,m in g.factor()[1]],flush=True)
  assert g.degree()==0
  from pickle import dump
  dump((guard.to_dict(),[x.to_dict() for x in rows],[(list(map(str,f.coeffs())),m) for f,m in g.factor()[1]]),
      open(f'/tmp/mf25-suprathreshold-weak-even-{name}.pkl','wb'))
 case('q-pole',h9,K(2)/5)
 case('t-pole',2*h9+h5,K(1)/3)
