from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,da,db,qa,qb,G0,H0,C0=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
rd=lambda P:K.from_dict({e[:2]:v for e,v in P.items()})
D1,D0,Q1,Q0,G,C=map(rd,(da,db,qa,qb,G0,C0)); U=[rd(H)//C for H in H0.values()]
def sat(P,H):
 while P and (g:=P.gcd(H)).total_degree():P=P//g
 return P
def fs(P):return [(T.degrees(),e,str(T) if T.total_degree()<10 else '') for T,e in P.factor()[1]]
F=Q1.gcd(Q0)
print('common Q pivot',fs(F),'coprime remainders',list(map(lambda X:X.degrees(),(Q1//F,Q0//F))),flush=True)
results={}
for label,pairs in [('q residual',[(Q1//F,Q0//F)]),('guard',[(C,G)]),('D-J loss',[(D1,D0)]),('residual',list(combinations(U,2)))]:
 arr=None
 for A,B in pairs:
  print('start',label,A.degrees(),B.degrees(),flush=True)
  Z=A.resultant(B,'b')
  print('norm computed',Z.degrees(),flush=True)
  arr=Z if arr is None else arr.gcd(Z)
  results[label]=arr.to_dict()
  dump(results,open('/tmp/mf25-resonance-D-exact-small.pkl','wb'))
 print(label,fs(arr),flush=True)
