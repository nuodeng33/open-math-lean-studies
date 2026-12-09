from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
C0,a0,b0=load(open('/tmp/mf25-resonance-infinity-q-only-guard-2.pkl','rb'))
_,W0,D0,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','h'))
rd=lambda P:K.from_dict({e+(0,):v for e,v in P.items()})
C,a,b=map(rd,(C0,a0,b0))
def fromq(P):
 d=max(e[4] for e in P)
 return K.from_dict({e[:3]+(d-e[4],):v for e,v in P.items()})
def rq(P):
 return K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
def homog(P):
 d=P.degrees()[3]
 return K.from_dict({e[:3]+(d-e[3],):v for e,v in P.to_dict().items()})
s=fromq(s0);W,D,DD,S,N=map(rq,(W0,D0,DD,S,N));P,Q=S//W,N//DD
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
def ev(F,j,u,v):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-v)**k*u**(d-k) for k in range(d+1)),K.constant(0))

from math import factorial
from flint import fmpq
I=[(i,j,k) for k in range(6) for j in range(6-k) for i in range(6-j-k)]
M=[]
F=[fromq(rows[i]) for i in (19,18,15)]+[W,homog(P),homog(Q),s]
for H in F:
 R=[]
 for i,j,k in I:
  G=cf(H,3,k)
  for z,n in [(0,i),(2,j)]:
   for _ in range(n):G=G.derivative(z)
  G=fmpq(1,factorial(i)*factorial(j))*G
  R.append(G)
 J=max(G.degrees()[2] for G in R)
 B=[(ev(G,2,a,b)*a**(J-G.degrees()[2]))%C for G in R]
 M.append((J,[G.to_dict() for G in B]))
 print('nonzero terms i,j,k in coefficients through total order 5',[I[j] for j in range(len(I)) if B[j]],flush=True)
dump((C.to_dict(),a.to_dict(),b.to_dict(),I,M),open('/tmp/mf25-resonance-infinity-q-only-W-local5.pkl','wb'))
