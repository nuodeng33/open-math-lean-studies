from pickle import load,dump
from fractions import Fraction as F
from itertools import combinations
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rq=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rq,(W0,DD,S,N,s0));P=P//W;Q=Q//D
Ps={**{str(i):rq(rows[i])for i in (19,18,15)},'W':W,'P':P,'Q':Q,'s0':T}
V={}
for n,H in Ps.items():
 D={}
 # For fixed powers of J and q, keep the monomials achieving a
 # maximal b/r pole weight on some positive ratio.
 for (b,r,j,q),v in H.to_dict().items():D.setdefault((j,q),{})[int(b),int(r)]=v
 X={}
 for (j,q),A in D.items():
  knots={F(0)}
  # Only the upper r envelope at each b-degree matters.
  B={}
  for (b,r),v in A.items():
   B[b]=max(r,B.get(b,-1))
  pts=sorted(B.items())
  if len(pts)>1:
   knots.update(F(r2-r1,b1-b2) for (b1,r1),(b2,r2) in combinations(pts,2) if F(r2-r1,b1-b2)>0)
  K=sorted(knots);S=K[1:]+[(x+y)/2 for x,y in zip(K,K[1:])]+[K[-1]+1]
  L=set()
  for s in S:
   h=max(s*b+r for b,r in pts)
   L.update((b,r)for b,r in pts if s*b+r==h)
  for b,r in L:X[b,r,j,q]=A[b,r]
 V[n]=X
 print(n,'all support',len(H.to_dict()),'b/r-active per J/q degree',len(X),flush=True)
dump(V,open('/tmp/mf25-resonance-infinity-br-bounded-support.pkl','wb'))
