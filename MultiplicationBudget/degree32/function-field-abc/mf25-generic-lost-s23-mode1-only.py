from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
_,O=load(open('/tmp/mf25-generic-lost-s23-odd-constantJ.pkl','rb'))
_,W,_,P=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);W=K.from_dict(W);H=K.from_dict(P[23])
def c(P,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
Q=[c(c(H,'s',0),'q',i)for i in (0,1)]+[K.from_dict(D[1][0])]+[K.from_dict(F)for F in O[1][2]]
V=[sat(Q[0].resultant(P,'J0'),W)for P in Q[1:]]
G=V[0]
for P in V[1:]:G=G.gcd(P)
print('mode 1 only biv gcd',[(F.degrees(),j)for F,j in G.factor()[1]],flush=True)
R=K.constant(0)
I=sorted(V,key=lambda F:len(F.to_dict()))
for X in I[1:]:
 R=R.gcd(I[0].resultant(X,'b'))
 print('mode 1 supports',[(str(f)if f.total_degree()<12 else f.total_degree(),n)for f,n in R.factor()[1]] if R else 'zero',flush=True)
 if R.total_degree()==0:break
dump((ns,[P.to_dict()for P in V],R.to_dict()),open('/tmp/mf25-generic-lost-s23-mode1-only.pkl','wb'))
