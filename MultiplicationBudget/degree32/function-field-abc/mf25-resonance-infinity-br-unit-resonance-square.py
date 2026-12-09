from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,ctx
from pickle import load
ctx.threads=1
_,_,_,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rd,(W,DD,S,N,s0));P=P//W;Q=Q//D
b0=fmpq(1,5);F=fmpq_poly([-5,15,-20,8])
for nm,H in [('W',W),('P',P),('Q',Q),('s0',T)]:
 M=max(3*b+r for b,r,J,q in H.to_dict()); A={}
 for (b,r,J,q),v in H.to_dict().items():
  if 3*b+r==M:A[0,0,J,q]=A.get((0,0,J,q),0)+v*b0**b
 G=K.from_dict(A)
 print(nm,'exponent',M,'leading factors',[(str(f),e)for f,e in G.factor()[1]],flush=True)
