"""Classify the spurious surface and the residual rank-drop support."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx, fmpq_poly,ctx
from itertools import combinations
ctx.threads=1
Z=fmpq_mpoly_ctx.get(('z','J0','q'));z,J,q=Z.gens()
K=fmpq_mpoly_ctx.get(('b','r','J0','q'))
H,A,B,_,M0=load(open('/tmp/mf25-resonance-compact-W-z17-jacobian.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
AA,BB,Bd,_,_=load(open('/tmp/mf25-resonance-compact-W-param-projection.pkl','rb'))
h,a,bd=map(Z.from_dict,(H,A,Bd))
C0=K.from_dict(next(d for d,m,idx in parts if len(idx)==3))
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
rn=(1-z*z)/3
T=C0.to_dict();db=C0.degrees()[0]
v=sum(((bn**e[0]%h)*(bd**(db-e[0])%h)*(rn**e[1]%h)*J**e[2]*c for e,c in T.items()),Z.constant(0))%h
print('surface component exact specialization at z17',v.degrees(),flush=True)
assert not v
M=[[Z.from_dict(x) for x in row] for row in M0]
R=fmpq_poly([H.get((i,0,0),0) for i in range(18)])
def cv(u):
 d={}
 for (i,j,k),v in u.to_dict().items():
  assert k==0
  d.setdefault(j,{})[i]=v
 return [fmpq_poly([d.get(j,{}).get(i,0) for i in range(max(d.get(j,{}),default=0)+1)])%R for j in range(max(d,default=-1)+1)]
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def inv(v):
 d,a,_=v.xgcd(R)
 assert d.degree()==0
 return a/d[0]
def monic(A):
 if not A:return A
 c=inv(A[-1]);return [(x*c)%R for x in A]
def rem(A,B):
 A=A[:]
 while len(A)>=len(B):
  j=len(A)-len(B);a=A.pop()
  for i in range(len(B)-1):A[j+i]=(A[j+i]-a*B[i])%R
  trim(A)
 return A
def gcd(A,B):
 if len(B)>len(A):A,B=B,A
 while B:
  B=monic(B);A,B=B,rem(A,B)
 return monic(A)
mins=[]
for i,j in combinations(range(3),2):
 for k,l in combinations(range(3),2):
  u=(M[i][k]*M[j][l]-M[i][l]*M[j][k])%h
  if u:mins.append(trim(cv(u)))
mins.sort(key=len)
F=mins[0]
for P in mins[1:]:
 F=gcd(F,P)
 print('exact rank-drop gcd partial degree',len(F)-1,flush=True)
 if len(F)==1:break
QA=cv(a)
while len(G:=gcd(F,QA))>1:
 # quotient by an exact common guard factor
 F0=F[:];Q=[fmpq_poly() for _ in range(len(F)-len(G)+1)]
 while len(F0)>=len(G):
  j=len(F0)-len(G);v=F0.pop();Q[j]=v
  for i in range(len(G)-1):F0[j+i]=(F0[j+i]-v*G[i])%R
  trim(F0)
 assert not F0
 F=Q
print('residual rank-drop degree with q slope unit',len(F)-1,flush=True)
dump((list(R),[list(c) for c in F]),open('/tmp/mf25-resonance-compact-W-z17-component-minors.pkl','wb'))
