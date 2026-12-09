from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
V0,R0,G0=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J'))
rd=lambda P:K.from_dict({e[:3]:v for e,v in P.items()})
a0=K.from_dict({e[:3]:v for e,v in s0.items() if not e[4]})
V=list(map(rd,V0));G=rd(G0);T=rd(next(P for P,m,i in parts if len(i)==3))
def cf(F,k):return K.from_dict({(b,r,0):v for (b,r,j),v in F.to_dict().items() if j==k})
def ev(F,A,B):
 d=F.degrees()[2]
 return sum((cf(F,k)*(-B)**k*A**(d-k) for k in range(d+1)),K.constant(0))
for C,m in G.factor()[1]:
 E=V[0]; x2,x1,x0=[cf(E,j) for j in (2,1,0)]
 if C.degrees()[0]==2:
  a=2*x2;b=x1
 else:
  X=V[1]
  L=[cf(X,k) for k in range(3)]
  b=(x2*L[0]-x0*L[2])%C;a=(x2*L[1]-x1*L[2])%C
 a,b=a%C,b%C
 assert a
 print('component',C.degrees(),'projected J denominator',a.degrees(),flush=True)
 for j,F in enumerate([*V,T,a0]):
  R=ev(F,a,b)%C
  print(j,'J recovered value degree',R.degrees(),len(R.to_dict()),flush=True)
 dump((C.to_dict(),a.to_dict(),b.to_dict()),open('/tmp/mf25-resonance-infinity-q-only-guard-'+str(C.degrees()[0])+'.pkl','wb'))
