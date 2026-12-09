from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
D0,R0,G0=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-centers.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','U','V','h'))
C=K.from_dict({e+(0,):v for e,v in G0.items()})
def hom(F):
 d=max(i-k-l for i,j,k,l in F)
 return K.from_dict({(j,k,l,d-i+k+l):v for (i,j,k,l),v in F.items()})
def rr(P):return {e[:3]+(e[4],):v for e,v in P.items()}
T=hom(next(P for P,m,i in parts if len(i)==3))
S=hom(rr(s0))
def cf(F,i,k):return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==k})
def ev(F,j,u,v):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-v)**k*u**(d-k) for k in range(d+1)),K.constant(0))
A,B=cf(S,2,1),cf(S,2,0)
a,b=cf(A,3,0)%C,cf(B,3,0)%C
assert a
print('leading guard zero',not ev(cf(T,3,0),2,a,b)%C,flush=True)
M=[]
for k in (19,18,15):
 H=hom(rr(rows[k]))
 print('high',k,'leading value zero',not ev(cf(H,3,0),2,a,b)%C,'exact ideal membership',not ev(H,2,A,B)%T,flush=True)
 V=cf(H,3,0)
 R=[V.derivative(0),V.derivative(1),V.derivative(2),cf(H,3,1)]
 J=max(X.degrees()[2] for X in R)
 M.append([(ev(X,2,a,b)*a**(J-X.degrees()[2]))%C for X in R])
N=[]
for (i,j),(k,l) in ((x,y)for x in combinations(range(3),2)for y in combinations(range(4),2)):
 X=(M[i][k]*M[j][l]-M[i][l]*M[j][k])%C
 if X:N.append((i,j,k,l,X.to_dict()))
print('nonzero normal minors',len(N),flush=True)
dump((C.to_dict(),a.to_dict(),b.to_dict(),N),open('/tmp/mf25-resonance-infinity-b-only-balanced-guard.pkl','wb'))
