from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,W,D,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);I={n:K.from_dict(P)for n,P in O.items()};G=K.from_dict(W)*K.from_dict(D)
def c(P,n,i):
 j=ns.index(n)
 return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (g:=P.gcd(G)).total_degree()>0:P=P//g
 return P
def rep(P,n,L,M):
 j=ns.index(n);d=P.degrees()[j]
 return sum((c(P,n,i)*(-M)**i*L**(d-i)for i in range(d+1)),K.constant(0))
a,b=c(c(I[17],'t',1),'J0',1),c(c(I[17],'t',1),'J0',0)
# Generic lost t17, where J is reconstructed from t17 lead and
# the ordinary s23 slope is still nonzero as a function.
P={n:rep(F,'J0',a,b)for n,F in I.items()}
GG=a*rep(G,'J0',a,b)

S={0:c(P[23],'s',0),1:c(P[23],'s',1)}

F=[sat(c(S[i],'q',j),GG) for i in (0,1) for j in (0,1)]
G=F[0]
for D in F[1:]:G=G.gcd(D)
print('q double loss plane gcd',[(str(g),m)for g,m in G.factor()[1]],flush=True)
Z=K.constant(0)
for J in F[1:]:
 Z=Z.gcd(F[0].resultant(J,'b'))
print('q double loss r support',[(str(g)if g.total_degree()<10 else g.total_degree(),m) for g,m in Z.factor()[1]],flush=True)
dump((ns,[p.to_dict()for p in F],GG.to_dict(),Z.to_dict()),open('/tmp/mf25-generic-lost-ts-qdouble.pkl','wb'))
