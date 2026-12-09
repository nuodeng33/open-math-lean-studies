from pickle import load,dump
from math import comb
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,H,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rd,(W,DD,S,N,s0));P=P//W;Q=Q//D
V={**{str(k):rd(H[k])for k in (19,18,15)},'W':W,'P':P,'Q':Q,'s0':T}
R={}
for n,F in V.items():
 D={};A=F.to_dict();M=max(int(i+j)for i,j,k,l in A)
 for (i,j,k,l),v in A.items():
  d=M-int(i+j)
  for t in range(d+1):
   e=tuple(map(int,(-t,3*i+2*j,k,l)))
   D[e]=D.get(e,0)+v*comb(d,t)*fmpq(-1,12)**(d-t)
 R[n]={e:str(v)for e,v in D.items()if v}
 print(n,len(F.to_dict()),len(R[n]),flush=True)
dump(R,open('/tmp/mf25-tropical-ratio32-shift.pkl','wb'))
