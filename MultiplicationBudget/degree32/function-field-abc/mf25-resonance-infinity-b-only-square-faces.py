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
V={}
for k,l in [(F(1,2),F(1)),(F(2),F(1)),(F(1),F(1,2)),(F(1),F(2)),(F(1),F(0)),(F(1),F(1))]:
 E=[]
 for n,X in [('W',W),('P',P),('Q',Q),('s0',T)]:
  A=X.to_dict(); M=max(int(b)-int(J)*k-int(q)*l for b,r,J,q in A)
  B=Z.from_dict({(r,J,q):v for (b,r,J,q),v in A.items() if int(b)-int(J)*k-int(q)*l==M})
  E.append(M)
  print(str(k),str(l),n,str(M),[str(f)if f.total_degree()<8 else str(f.degrees()) for f,m in B.factor()[1]],flush=True)
 print('naive tau exponent',str(E[0]+E[1]+E[2]-2*E[3]),flush=True)
