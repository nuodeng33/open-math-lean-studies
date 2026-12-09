"""Exact degree-two b check; do not count b extensions as original residue."""
from pathlib import Path
from flint import fmpq_poly
s=Path(__file__).with_name('mf25-resonance-p0-low-singular-project.py').read_text()
exec(s[:s.index("print('high and freeze")])
f=fmpq_poly([-21,0,68]);zero=fmpq_poly()
def fp(w):
 return fmpq_poly([w.get(i,0) for i in range(max(w,default=0)+1)])%f
def trim(x):
 while x and not x[-1]:x.pop()
 return x
def ev(X):
 z={}
 for (b,J,s,q,t,T,a),v in X.to_dict().items():
  assert not any((J,s,t,T,a))
  z.setdefault(q,{})[b]=v
 return trim([fp(z.get(i,{})) for i in range(max(z,default=-1)+1)])
def iv(x):
 a,b,_=x.xgcd(f);assert a.degree()==0
 return (b/a[0])%f
def rem(A,B):
 u=iv(B[-1]);A=A[:]
 while len(A)>=len(B):
  j=len(A)-len(B);z=A[-1]*u%f
  for i,x in enumerate(B):A[i+j]=(A[i+j]-z*x)%f
  trim(A)
 return A
def gcd(A,B):
 while B:A,B=B,rem(A,B)
 return A
def pair(x,y):return c(x,'g',1)*c(y,'g',0)-c(x,'g',0)*c(y,'g',1)
L=[c(Z[18],'g',1),c(Z[18],'g',0)]+[pair(Z[i],Z[j]) for i,j in ((23,19),(23,15),(19,15))]
H=[]
for x in L:H=gcd(H,ev(x))
print('at b²=21/68: finite q gcd degree',len(H)-1,flush=True)
assert H
for j in (23,19,15):
 for i in (0,1): H=gcd(H,ev(c(Z[j],'g',i)))
print('all remaining g rows vanish only if constant gcd',len(H)-1,flush=True)
assert len(H)==1
