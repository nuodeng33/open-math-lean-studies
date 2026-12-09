from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q')); rq=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,S0=map(rq,(W0,DD,S,N,s0));P=P//W;Q=Q//D
V={'19':rq(rows[19]),'18':rq(rows[18]),'15':rq(rows[15]),'W':W,'P':P,'Q':Q,'s0':S0}
R=fmpq(2,3)
def shift(T):
 A={}
 for (b,r,J,q),v in T.to_dict().items():
  for i in range(r+1):
   e=tuple(map(int,(b,J,q,i)))
   A[e]=A.get(e,0)+v*comb(int(r),i)*R**(r-i)
 return {e:v for e,v in A.items() if v}
def pr(A):
 # c+k*u+y*v+a*w, k in [0,1), y,a>0. Strict if
 # positive y/a coefficient or constant term, so safe at k=0.
 def dominates(P,Q):
  c,u,v,w=[x-y for x,y in zip(P,Q)] # P-Q
  return v>=0 and w>=0 and c>=0 and c+u>=0 and (v or w or c)
 return {P:c for P,c in A.items() if not any(dominates(P,Q) for Q in A)}
G={}
for C in ('J-small','q-small'):
 print(C,flush=True); B={}
 for name,T in V.items():
  A=shift(T)
  if C=='J-small':
   # j=1+y, q=k; c=jexp-bexp, k multiplies qexp.
   A={(j-b,q,j,a):v for (b,j,q,a),v in A.items()}
  else:
   # j=k, q=1+y
   A={(q-b,j,q,a):v for (b,j,q,a),v in A.items()}
  B[name]=pr(A)
  print(name,len(B[name]),sorted(B[name]),flush=True)
 G[C]=B
dump(G,open('/tmp/mf25-resonance-infinity-b-only-corner-support.pkl','wb'))
