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
L,M=c(P[23],'s',1),c(P[23],'s',0)
GG*=L
Q={n:sat(rep(F,'s',L,M),GG)for n,F in P.items() if n in (17,19,18,15)}
assert not any(e[ns.index('t')] for e in Q[17].to_dict())
assert not any(e[ns.index('t')] for e in Q[19].to_dict())
E=sat(c(Q[18],'t',1)*c(Q[15],'t',0)-c(Q[18],'t',0)*c(Q[15],'t',1),GG)
for n,F in list(Q.items())+[('joint_t',E)]:print(n,F.degrees(),len(F.to_dict()),flush=True)
R={}
for n,F in [(19,Q[19]),('joint_t',E)]:
 Z=Q[17].resultant(F,'q');T=sat(Z,GG)
 print('r,b resultant',n,T.degrees(),len(T.to_dict()),flush=True)
 R[n]=T
H=R[19].gcd(R['joint_t'])
print('common degrees',H.degrees(),[(f.degrees(),n)for f,n in H.factor()[1]],flush=True)
dump((ns,{n:F.to_dict()for n,F in Q.items()},E.to_dict(),{n:F.to_dict()for n,F in R.items()},GG.to_dict()),open('/tmp/mf25-generic-lost-high-t17-scout.pkl','wb'))
