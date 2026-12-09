from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
ns,W,D,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);F=K.from_dict(O[23]);G=K.from_dict(W)*K.from_dict(D)
def c(P,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
P=[sat(c(c(F,'s',i),'q',j),G) for i in (0,1) for j in (0,1)]
for i,A in enumerate(P):print(i,A.degrees(),len(A.to_dict()),flush=True)
R=[]
for i,j in combinations(range(4),2):
 A=P[i].resultant(P[j],'J0')
 R.append(A);print('resultant',i,j,A.degrees()if A else None,flush=True)
C=K.constant(0)
for A in R:C=C.gcd(A)
print('common',[(f.degrees(),i)for f,i in C.factor()[1]],flush=True)
dump((ns,[A.to_dict()for A in P],G.to_dict(),[A.to_dict()for A in R],C.to_dict()),open('/tmp/mf25-generic-lost-s23-both-q.pkl','wb'))
