from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-odd-constantJ.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns)
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'));W=K.from_dict(W)
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
out={}
for n,(T,C,L) in D.items():
 V=[sat(K.from_dict(z),W)for z in T]
 assert V[0].gcd(V[1]).gcd(V[2]).total_degree()==0
 R=[V[0].resultant(X,'b')for X in V[1:]]
 Z=R[0].gcd(R[1])
 print(n,'odd finite r candidates after W',[(str(f)if f.total_degree()<10 else f.total_degree(),j)for f,j in Z.factor()[1]],flush=True)
 out[n]=([X.to_dict()for X in V],Z.to_dict())
 dump((ns,out),open('/tmp/mf25-generic-lost-s23-finite-plane.pkl','wb'))
