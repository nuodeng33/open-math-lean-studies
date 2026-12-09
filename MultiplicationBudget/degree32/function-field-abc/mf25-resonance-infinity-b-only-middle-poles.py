from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from fractions import Fraction as F
ctx.threads=1
_,_,_,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,D,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));Z=fmpq_mpoly_ctx.get(('r','U','V'))
rq=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,P,Q,T=map(rq,(W0,D,S,N,s0));P=P//W;Q=Q//D

r,U,V=Z.gens()
def substitute_u(A,a,b):
 n=A.degrees()[1]
 return sum((c*r**i*a**j*b**(n-j)*V**k for (i,j,k),c in A.to_dict().items()),Z.constant(0))
for l in (F(0),F(1,2),F(2)):
 A=T.to_dict();M=max(int(b)-int(J)-int(q)*l for b,r,J,q in A)
 B=Z.from_dict({(r,J,q):v for (b,r,J,q),v in A.items() if int(b)-int(J)-int(q)*l==M})
 print(l,'s0 along T:',[str(f) for f,m in substitute_u(B,3*r-2,Z.constant(20)).factor()[1]],flush=True)
 print(l,'s0 along r=2/3:',[str(f) for f,m in Z.from_dict({(0,j,k):sum(v*fmpq(2,3)**i for (i,x,y),v in B.to_dict().items() if (x,y)==(j,k))for j,k in {(j,k)for i,j,k in B.to_dict()}}).factor()[1]],flush=True)
