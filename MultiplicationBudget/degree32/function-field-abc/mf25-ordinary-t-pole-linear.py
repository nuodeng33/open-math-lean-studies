from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,G,O=load(open('/tmp/mf25-ordinary-t-pole-scout.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);X={n:K.from_dict(P)for n,(e,P)in O.items()};G=K.from_dict(G)
v=ns.index('J0')
def c(P,a):return K.from_dict({e[:v]+(0,)+e[v+1:]:w for e,w in P.to_dict().items()if e[v]==a})
def sat(P,G):
 while P and (d:=P.gcd(G)).total_degree()>0:P=P//d
 return P
def repl(P,L,M):
 d=P.degrees()[v]
 P=sum((c(P,i)*(-M)**i*L**(d-i) for i in range(d+1)),K.constant(0))
 return P
a,b=c(X[17],1),c(X[17],0);u,v0=c(X[18],1),c(X[18],0)
R={}
for idx in [17,18]:
 L,M=(a,b) if idx==17 else(u,v0)
 X2={n:repl(P,L,M)for n,P in X.items()};B=L*repl(G,L,M)
 E1=sat(X2[35-idx],B);E2=sat(X2['freeze'],B)
 print('pivot',idx,'joint gcd',[(g.degrees(),m)for g,m in E1.gcd(E2).factor()[1]],flush=True)
 res=E1.resultant(E2,'b')
 print('pivot',idx,'r support',[(str(g) if g.total_degree()<8 else g.total_degree(),m)for g,m in res.factor()[1]]if res else 'zero',flush=True)
 R[idx]=(L.to_dict(),M.to_dict(),E1.to_dict(),E2.to_dict(),B.to_dict())
for n,A,B in [(17,a,b),(18,u,v0)]:
 z=A.resultant(B,'b')
 print('lost pivot',n,'a,b support',[(str(g) if g.total_degree()<8 else g.total_degree(),m)for g,m in z.factor()[1]] if z else 'zero')
dump(R,open('/tmp/mf25-ordinary-t-pole-linear.pkl','wb'))
