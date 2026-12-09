from pickle import load
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,F0,*_=load(open('/tmp/mf25-generic-lost-s23-both-q.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);W=K.from_dict(W)
def c(P,i):
 j=ns.index('J0');return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
for n in (0,1,'both'):
 PP=[K.from_dict(D[n][0])]if n!='both'else [K.from_dict(z)for z in F0]
 P=[sat(c(U,i),W)for U in PP for i in range(U.degrees()[2]+1)]
 P=[U for U in P if U]
 C=P[0]
 for U in P[1:]:C=C.gcd(U)
 print(n,'plane coefficient gcd',[(f.degrees(),j)for f,j in C.factor()[1]],flush=True)
 R=K.constant(0)
 for A,B in combinations(P,2):
  R=R.gcd(A.resultant(B,'b'))
  if R and not R.total_degree():break
 print(n,'r support for free J',[(str(f)if f.total_degree()<12 else f.total_degree(),i)for f,i in R.factor()[1]]if R else 'zero',flush=True)
