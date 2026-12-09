import json,sys
from pathlib import Path
from fractions import Fraction as Q
from math import comb
raw=json.loads(Path(sys.argv[1]).read_text())
N=10
u0=Q(-1,6)
def coeffs(name):
 D=max(2*i+j for i,j,c in raw[name])
 T={}
 for i,j,c in raw[name]:
  n=D-2*i-j
  if n>N:continue
  c=Q(c)
  for h in range(min(i,N-n)+1):
   k=(n,h)
   T[k]=T.get(k,Q(0))+c*comb(i,h)*u0**(i-h)
 return {k:v for k,v in T.items() if v}
Z,W=map(coeffs,('z','w'))
print('326 origins',[x.get((0,0),0) for x in (Z,W)],'linear',[x.get((0,1),0) for x in (Z,W)])
assert all(x.get((0,0),0)==0 for x in (Z,W))
if not Z.get((0,1),0):Z,W=W,Z
a=Z[0,1]
def mul(x,y,n):
 return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(n+1)]
def evaluate(F,x,n):
 p=[[Q(1)]+[Q(0)]*n]
 for k in range(1,n+1):p.append(mul(p[-1],x,n))
 return sum(c*p[h][n-d] for (d,h),c in F.items() if d+h<=n)
x=[Q(0)]*(N+1)
for n in range(1,N+1):
 x[n]=-evaluate(Z,x,n)/a
 assert evaluate(Z,x,n)==0
 v=evaluate(W,x,n)
 print('326 n',n,'u coefficient',x[n],'other residual',v)
 if v:
  print('326 excluded depth',n)
  break
else:
 print('326 unresolved')
