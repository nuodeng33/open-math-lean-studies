from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,W,D,X=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns)
Q={n:K.from_dict(P)for n,P in X.items()}
print(ns,list(Q),flush=True)
for n,P in Q.items():print(n,'full degrees',P.degrees(),flush=True)
def select(P,axis,value):
 j=ns.index(axis);return K.from_dict({e[:j]+(0,)+e[j+1:]:c for e,c in P.to_dict().items()if e[j]==value})
N=K.from_dict(W)*K.from_dict(D)
out={}
for n,P in Q.items():
 if n=='freeze':P=select(P,'tau',0)
 P=select(P,'s',0)
 if not P:continue
 e=P.degrees()[ns.index('t')]
 P=select(P,'t',e)
 assert P
 out[n]=(e,P.to_dict())
 print(n,e,P.degrees(),len(P.to_dict()),[(g.degrees(),m)for g,m in P.factor()[1]],flush=True)
print('note actual mode require use structural t degree before s=0 if coefficients of t powers vanish under s=0',flush=True)
dump((ns,N.to_dict(),out),open('/tmp/mf25-ordinary-t-pole-scout.pkl','wb'))
