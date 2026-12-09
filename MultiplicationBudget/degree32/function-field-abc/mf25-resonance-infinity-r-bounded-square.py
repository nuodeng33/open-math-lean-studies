from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
W,D,DD,S,N,T=map(rd,(W,D,DD,S,N,s0))
U,V=fmpq(1,48),fmpq(-15,2)
for n,F in [('W',W),('D',D),('P',S//W),('Q',N//DD),('s0',T)]:
 d=F.to_dict();m=max(r-J-q for b,r,J,q in d)
 L=K.from_dict({(b,0,J,q):a for (b,r,J,q),a in d.items() if r-J-q==m})
 A={}
 for (b,r,J,q),a in d.items():
  if r-J-q==m:A[b,0,0,0]=A.get((b,0,0,0),0)+a*U**J*V**q
 sl=K.from_dict(A)
 print(n,m,'lead factors',[str(f) for f,m in L.factor()[1]],'at forced U,V',sl,flush=True)
