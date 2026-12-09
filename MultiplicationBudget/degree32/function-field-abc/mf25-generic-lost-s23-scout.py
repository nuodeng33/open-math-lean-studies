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

t1,t0=c(I[17],'t',1),c(I[17],'t',0)
GG=t1*G
S={i:c(I[23],'s',i)for i in (0,1)}
D={}
for mode in (0,1):
 L,M=c(S[mode],'q',1),c(S[mode],'q',0)
 if not L:continue
 GG0=L*rep(GG,'q',L,M)
 Y=sat(rep(S[1-mode],'q',L,M),GG0)
 P={n:sat(rep(rep(I[n],'t',t1,t0),'q',L,M),GG0)for n in (19,18,15)}
 A={n:(c(F,'s',1),c(F,'s',0))for n,F in P.items()}
 for n,F in [(23,Y),*P.items()]: print(mode,n,F.degrees(),len(F.to_dict()),flush=True)
 R=[]
 for n,m in ((19,18),(19,15)):
  V=sat(A[n][0]*A[m][1]-A[n][1]*A[m][0],GG0)
  R.append(V)
  print(mode,'det',n,m,V.degrees(),len(V.to_dict()),'gcd H23',Y.gcd(V).degrees(),flush=True)
 D[mode]=(Y.to_dict(),{n:F.to_dict()for n,F in P.items()},[V.to_dict()for V in R],GG0.to_dict())
dump((ns,D),open('/tmp/mf25-generic-lost-s23-scout.pkl','wb'))
