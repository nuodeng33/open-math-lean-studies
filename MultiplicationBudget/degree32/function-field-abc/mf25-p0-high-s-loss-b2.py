"""Exact guard gcd over the candidate normalized b residue on the alternate q pivot."""
from flint import ctx,fmpq_poly,fmpq_mpoly_ctx
from pickle import load
from sys import argv
ctx.threads=1
mode=argv[1] if len(argv)>1 else "q23s"
names,A,G,Y,R=load(open(f'/tmp/mf25-p0-high-s-loss-vertical-k-{mode}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
U=[u for u,m in K.from_dict(R).factor()[1] if u.degrees()[0]==2];assert len(U)==1
U=U[0].to_dict(); f=fmpq_poly([U.get((j,0,0,0,0,0),0) for j in range(3)])
def inv(x):
 a,b,_=x.xgcd(f);assert a.degree()==0
 return (b/a[0])%f
def ev(P):
 X={}
 for (z,g,*rest),a in P.items():
  assert not any(rest)
  X.setdefault(g,{})[z]=a
 return trim([fmpq_poly([X.get(g,{}).get(i,0) for i in range(max(X.get(g,{}),default=0)+1)])%f for g in range(max(X,default=-1)+1)])
def trim(P):
 while P and not P[-1]:P.pop()
 return P
def div(A,B):
 A=A[:];S=[fmpq_poly()]*(max(0,len(A)-len(B)+1));u=inv(B[-1])
 while len(A)>=len(B):
  j=len(A)-len(B);z=(A[-1]*u)%f;S[j]=z
  for i,b in enumerate(B):A[i+j]=(A[i+j]-z*b)%f
  trim(A)
 return trim(S),A
def gcd(A,B):
 while B:A,B=B,div(A,B)[1]
 return A
H=ev(A)
for x in Y.values():H=gcd(H,ev(x))
print('exact g gcd pre-guard',len(H)-1,flush=True)
u=ev(G)
while len(B:=gcd(H,u))>1:
 H,z=div(H,B);assert not z
print('exact g gcd post-guard',len(H)-1,flush=True)
assert len(H)==1
