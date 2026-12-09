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
 D={}
 for (i,j,k,l),v in F.to_dict().items():
  for t in range(i+1):
   e=tuple(map(int,(-t,2*i+j,k,l)))
   D[e]=D.get(e,0)+v*comb(int(i),t)*fmpq(-1,6)**(i-t)
 R[n]={e:str(v)for e,v in D.items()if v}
 print(n,len(F.to_dict()),len(R[n]),flush=True)
dump(R,open('/tmp/mf25-tropical-ratio2-shift.pkl','wb'))
