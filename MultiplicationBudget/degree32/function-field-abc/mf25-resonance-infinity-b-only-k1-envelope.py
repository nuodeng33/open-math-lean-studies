from pickle import load
from flint import fmpq_mpoly_ctx,ctx
from fractions import Fraction as F
ctx.threads=1
_,_,_,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,D,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));Z=fmpq_mpoly_ctx.get(('r','U','V'))
rq=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,P,Q,T=map(rq,(W0,D,S,N,s0));P=P//W;Q=Q//D

for n,X in [('W',W),('P',P),('Q',Q),('s0',T)]:
 E={}
 for (b,r,J,q),a in X.to_dict().items():E[q]=max(E.get(q,-100),b-J)
 print(n, sorted(E.items()),flush=True)
