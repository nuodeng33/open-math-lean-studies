from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,W,D,X=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);P={n:K.from_dict(F)for n,F in X.items()};G=K.from_dict(W)*K.from_dict(D)
b,r,J,s,q,t,Tau=K.gens()
def c(F,n,i):
 k=ns.index(n)
 return K.from_dict({e[:k]+(0,)+e[k+1:]:a for e,a in F.to_dict().items()if e[k]==i})
def sat(F):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
for n in (17,18,15):
 A=c(P[n],'t',1);print(n,A.degrees(),flush=True)
 if A.degrees()[ns.index('q')]==1:
  for m in (19,23):
   x=c(A,'q',1);y=c(P[m],'q',1);print(n,m,'quot',x//y if not x%y else None,flush=True)
P[15]=P[15]+t*P[23]
assert c(P[15],'t',1).degrees()[ns.index('q')]==0
out={}
for mode in ('qfast','critical','tfast','qintegral'):
 if mode=='qintegral':
  F={n:c(P[n],'t',1) if n in (17,18,15)else P[n] for n in (17,18,15,19,23)}
 else:
  F={n:c(P[n],'q',1)for n in (19,23)}
  for n in (17,18,15):
   C=c(c(P[n],'t',0),'q',3);A=c(P[n],'t',1)
   assert A.degrees()[ns.index('q')]==0
   F[n]=C if mode=='qfast'else (A if mode=='tfast'else C+t*A)
 F['freeze0']=c(P['freeze'],'tau',0)
 F={n:sat(A)for n,A in F.items()}
 print(mode,[(n,A.degrees()if A else None,len(A.to_dict()))for n,A in F.items()],flush=True)
 out[mode]={n:A.to_dict()for n,A in F.items()}
dump((ns,G.to_dict(),out),open('/tmp/mf25-beta3-first-unbounded-normal-scout.pkl','wb'))
