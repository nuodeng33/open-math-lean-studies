from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
from fractions import Fraction as F
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','U','V'));r,u,v=K.gens()
def face(X,k,l):
 M=max(int(b)-int(J)*k-int(q)*l for b,r,J,_,q,*_ in X)
 A={}
 for (b,r,J,_,q,*_),c in X.items():
  if int(b)-int(J)*k-int(q)*l==M:A[r,J,q]=c
 T=K.from_dict(A)
 assert T
 for z in (u,v):
  while T%z==0:T=T//z
 return T
D={}
for k,l in [(F(1,2),F(1,2)),(F(1,2),F(2)),(F(2),F(1,2)),(F(2),F(2)),(F(1,2),F(0)),(F(2),F(0))]:
 S=[face(rows[j],k,l) for j in (19,18,15)]
 print('case k,l sample',str(k),str(l),'faces', [[str(f) if f.total_degree()<10 else str(f.degrees()) for f,m in H.factor()[1]]for H in S],flush=True)
 a=None
 for name in ('U','V'):
  if not any(H.degrees()[1 if name=='U'else 2]>0 for H in S):continue
  R=[A.resultant(B,name) for A,B in combinations(S,2)];X=R[0].gcd(R[1]).gcd(R[2])
  print('projection',name,[(f.degrees(),m,str(f) if f.total_degree()<8 else '')for f,m in X.factor()[1]],flush=True)
  a=(name,X.to_dict())
 D[str(k),str(l)]=([H.to_dict()for H in S],a)
dump(D,open('/tmp/mf25-resonance-infinity-b-only-open-chambers.pkl','wb'))
