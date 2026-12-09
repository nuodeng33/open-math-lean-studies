from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,P,G,RR,C=load(open('/tmp/mf25-generic-lost-s23-both-q.pkl','rb'))
_,W,_,O=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);P=[K.from_dict(F)for F in P];G=K.from_dict(G);W=K.from_dict(W)
F=K.from_dict(O['freeze']);v=ns.index('J0');x=K.gens()[v]
F0=K.from_dict({e:w for e,w in F.to_dict().items()if not(e[3]or e[6])})
def c(P,i):return K.from_dict({e[:v]+(0,)+e[v+1:]:w for e,w in P.to_dict().items()if e[v]==i})
def rep(P,L,M):
 d=P.degrees()[v]
 return sum((c(P,i)*(-M)**i*L**(d-i)for i in range(d+1)),K.constant(0))
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
O={}
for n in (2,3):
 a,b=c(P[n],1),c(P[n],0)
 GG=a*rep(G,a,b)
 V=[sat(rep(U,a,b),GG)for i,U in enumerate(P)if i!=n]+[sat(rep(F0,a,b),GG)]
 X=[V[0].resultant(Z,'b')for Z in V[1:]]
 C=X[0].gcd(X[1]).gcd(X[2])
 print(n,'plane gcd',[(f.degrees(),j)for f,j in V[0].gcd(V[1]).gcd(V[2]).factor()[1]],'r odd necessary support',[(str(f)if f.total_degree()<12 else f.total_degree(),j)for f,j in C.factor()[1]]if C else 'zero',flush=True)
 O[n]=([U.to_dict()for U in V],GG.to_dict(),C.to_dict())
A=[sat(c(P[i],j),W)for i in (2,3)for j in (0,1)]
T=K.constant(0)
for V in A[1:]:T=T.gcd(A[0].resultant(V,'b'))
print('both J pivots off after W',[(str(F)if F.total_degree()<12 else F.total_degree(),j)for F,j in T.factor()[1]]if T else 'zero',flush=True)
dump((ns,O,[F.to_dict()for F in A],T.to_dict()),open('/tmp/mf25-generic-lost-s23-both-q-linear.pkl','wb'))
