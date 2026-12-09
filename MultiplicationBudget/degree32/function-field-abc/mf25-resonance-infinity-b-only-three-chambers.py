from pickle import load
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,ctx
from fractions import Fraction
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-faces.pkl','rb'))
_,_,_,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','U','V'))
def coeff(P,H,i):
 E={}
 for e,v in P.items():
  k=e[i];j=e[0];E.setdefault(k,{})[j]=E.setdefault(k,{}).get(j,0)+v
 return [fmpq_poly([E.get(k,{}).get(j,0) for j in range(1+max(E.get(k,{}),default=0))])%H for k in range(1+max(E,default=-1))]
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def gcd(A,B,H):
 A,B=trim(A[:]),trim(B[:])
 while B:
  G,u,v=B[-1].xgcd(H);assert G==1
  B=[c*u%H for c in B]
  while len(A)>=len(B):
   t=A[-1];s=len(A)-len(B)
   for j,v in enumerate(B):A[s+j]=(A[s+j]-t*v)%H
   trim(A)
  A,B=B,A
 return A
for ks,ls,idx in [('1/2','1',2),('2','1',2),('1','2',1)]:
 F,P=D[ks,ls];k,l=map(Fraction,(ks,ls))
 a=max(int(b)-int(J)*k-int(q)*l for b,r,J,_,q,*_ in s0)
 E={};m=min(e[3 if idx==2 else 4]for e in s0 if int(e[0])-int(e[2])*k-int(e[4])*l==a) if False else 0
 for (b,r,J,_,q,*_),v in s0.items():
  if int(b)-int(J)*k-int(q)*l==a:E[r,J,q]=v
 T=K.from_dict(E)
 X=K.gens()[3-idx]
 while T%X==0:T=T//X
 assert all(e[3-idx]==0 for e in T.to_dict())
 for H,m in K.from_dict(P[1]).factor()[1]:
  d=H.degrees()[0]
  if not d%2:continue
  X=fmpq_poly([H.to_dict().get((i,0,0),0)for i in range(d+1)])
  U=[]
  for A in F:U=gcd(U,coeff(A,X,idx),X)
  V=gcd(U,coeff(T.to_dict(),X,idx),X)
  print(ks,ls,'odd r',X,'high gcd degree',len(U)-1,'s0 joint gcd degree',len(V)-1,
    's0 joint poly',V if d<4 else '-',flush=True)
