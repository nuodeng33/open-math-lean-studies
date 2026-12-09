from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
C0,a0,b0=load(open('/tmp/mf25-resonance-infinity-q-only-guard-6.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','h'))
rd=lambda P:K.from_dict({e+(0,):v for e,v in P.items()})
C,a,b=map(rd,(C0,a0,b0))
T=K.from_dict(next(P for P,m,ix in parts if len(ix)==3))
def fromq(P):
 d=max(e[4] for e in P)
 return K.from_dict({e[:3]+(d-e[4],):v for e,v in P.items()})
s=fromq(s0)
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
def ev(F,j,u,v):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-v)**k*u**(d-k) for k in range(d+1)),K.constant(0))
M=[]
for q in (19,18,15):
 H=fromq(rows[q])
 assert ev(H,3,cf(s,3,1),cf(s,3,0))%T==0
 L=cf(H,3,0)
 R=[L.derivative(0),L.derivative(2),cf(H,3,1)]
 J=max(F.degrees()[2] for F in R)
 M.append([(ev(F,2,a,b)*a**(J-F.degrees()[2]))%C for F in R])
 print('local high membership verified',q,flush=True)

V=[]
for (i,j),(k,l) in ((v,w) for v in combinations(range(3),2) for w in combinations(range(3),2)):
 u=(M[i][k]*M[j][l]-M[i][l]*M[j][k])%C
 if u:
  V.append((i,j,k,l,u.to_dict()))
  print('nonzero minor',i,j,k,l,u.degrees(),flush=True)
R=(ev(cf(s,3,1),2,a,b))%C
dump((C.to_dict(),a.to_dict(),b.to_dict(),R.to_dict(),V),open('/tmp/mf25-resonance-infinity-q-only-C6-rank-data.pkl','wb'))
