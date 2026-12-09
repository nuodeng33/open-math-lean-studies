from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
C0,a0,b0=load(open('/tmp/mf25-resonance-infinity-J-only-guard-curve.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','q','h'))
rd=lambda P:K.from_dict({e+(0,):v for e,v in P.items()})
C,a,b=map(rd,(C0,a0,b0))
def hom(P,idx):
 d=max(e[idx] for e in P)
 return K.from_dict({e[:2]+(e[4] if len(e)>=5 else e[3],d-e[idx]):v for e,v in P.items()})
T=hom(next(P for P,m,ix in parts if len(ix)==3),2)
s=hom(s0,2)
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
def ev(F,j,u,v):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-v)**k*u**(d-k) for k in range(d+1)),K.constant(0))
M=[]
for q in (19,18,15):
 H=hom(rows[q],2)
 E=ev(H,2,cf(s,2,1),cf(s,2,0))
 assert E%T==0
 L=cf(H,3,0)
 R=[L.derivative(0),L.derivative(2),cf(H,3,1)]
 J=max(F.degrees()[2] for F in R)
 M.append([(ev(F,2,a,b)*a**(J-F.degrees()[2]))%C for F in R])
 print('local high membership verified',q,flush=True)
V=[]
for (i,j),(k,l) in ((v,w) for v in combinations(range(3),2) for w in combinations(range(3),2)):
 u=(M[i][k]*M[j][l]-M[i][l]*M[j][k])%C
 if u:
  print('generic normal rank 2 certified, nonzero minor rows and columns',i,j,k,l,u.degrees(),flush=True)
  V.append((i,j,k,l,u.to_dict()))
assert V
dump((C.to_dict(),a.to_dict(),b.to_dict(),V),open('/tmp/mf25-resonance-infinity-J-only-rank-data.pkl','wb'))
