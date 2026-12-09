"""Ordinary high pivots on D=0: reduce t and the single free even input g."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
free=argv[1] if len(argv)>1 else "a"
ctx.threads=1
names,D,H=load(open('/tmp/mf25-resonance-active-low-singular-high'+('' if free=='a' else '-'+free)+'.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);guard=K.from_dict(D)
R={n:K.from_dict(f) for n,f in H.items()}
def c(X,k,e):
 j=names.index(k)
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in X.to_dict().items() if v[j]==e})
def sat(X,g):
 while X and (u:=X.gcd(g)).total_degree()>0:X=X//u
 return X
t1,t0=c(R[17],'t',1),c(R[17],'t',0)
assert t1 and t1.degrees()[-1]==0
Z={n:sat(t1*c(X,'t',0)-t0*c(X,'t',1),guard*t1) for n,X in R.items() if n!=17}
g1,g0=c(Z[18],'g',1),c(Z[18],'g',0)
assert g1
G=guard*t1*g1
V={n:sat(g1*c(X,'g',0)-g0*c(X,'g',1),G) for n,X in Z.items() if n!=18}
print('high and freeze projected',[(n,X.degrees(),len(X.to_dict())) for n,X in V.items()],flush=True)
from itertools import combinations
F=None
for i,j in combinations([23,19,15],2):
 x=sat(V[i].resultant(V[j],'q'),G)
 if not x:continue
 print('q resultant',i,j,x.degrees(),len(x.to_dict()),flush=True)
 F=x if F is None else F.gcd(x)
 if F.total_degree()==0:break
print('common curve of q-resultants',F.degrees(),flush=True)
dump((names,G.to_dict(),{n:X.to_dict() for n,X in V.items()},F.to_dict()),open('/tmp/mf25-resonance-active-low-singular-project'+('' if free=='a' else '-'+free)+'.pkl','wb'))
