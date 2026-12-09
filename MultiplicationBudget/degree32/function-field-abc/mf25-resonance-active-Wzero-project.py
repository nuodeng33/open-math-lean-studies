"""Project t,s while retaining the exact quadratic W=0 relation in b."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
names,W0,Wi,D,Y=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
Z={i:K.from_dict(y) for i,y in Y.items()}
P=K.from_dict(W0);guard=K.from_dict(Wi)*K.from_dict(D)
def c(x,k,e):
 j=names.index(k)
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in x.to_dict().items() if v[j]==e})
def sat(X,g):
 while X and (d:=X.gcd(g)).total_degree()>0:X=X//d
 return X
a=c(P,'b',2);assert a.degrees()[0]==0
b=K.gens()[0];guard*=a
def rem(X):
 while X and (d:=X.degrees()[0])>1:X=sat(a*X-b**(d-2)*c(X,'b',d)*P,a)
 return X
t1,t0=c(Z[17],'t',1),c(Z[17],'t',0)
assert t1.degrees()[3]==0
T={i:rem(sat(t1*c(Z[i],'t',0)-t0*c(Z[i],'t',1),guard*t1)) for i in (18,15)}
T.update({i:rem(Z[i]) for i in (23,19,'freeze')})
s1,s0=c(T[23],'s',1),c(T[23],'s',0)
G=guard*t1*s0*s1
R={i:rem(sat(s1*c(T[i],'s',0)-s0*c(T[i],'s',1),G)) for i in (19,18,15)}
X=T['freeze']
R['freeze']=rem(sat(s1**2*c(X,'s',0)-s1*s0*c(X,'s',1)+s0**2*c(X,'s',2),G))
for i,x in R.items():print(i,x.degrees(),len(x.to_dict()),flush=True)
dump((names,P.to_dict(),G.to_dict(),{i:y.to_dict() for i,y in R.items()}),open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','wb'))
