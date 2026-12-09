"""Preserve the response square while clearing the two affine chart variables."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,W,D,X=load(open('/tmp/mf25-resonance-p0-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);g=K.from_dict(W)*K.from_dict(D)
Z={k:K.from_dict(x) for k,x in X.items()}
def c(f,v,e):
 j=names.index(v)
 return K.from_dict({k[:j]+(0,)+k[j+1:]:a for k,a in f.to_dict().items() if k[j]==e})
def sat(f,g):
 while f and (u:=f.gcd(g)).total_degree()>0:f=f//u
 return f
t1,t0=c(Z[17],'t',1),c(Z[17],'t',0)
assert t1 and t1.degrees()[names.index('s')]==0
C={i:sat(t1*c(Z[i],'t',0)-t0*c(Z[i],'t',1),g*t1) for i in (18,15)}
C.update({i:Z[i] for i in (23,19,'freeze')})
s1,s0=c(C[23],'s',1),c(C[23],'s',0)
assert s1 and s0
GG=g*t1*s1*s0
R={i:sat(s1*c(C[i],'s',0)-s0*c(C[i],'s',1),GG) for i in (19,18,15)}
F=C['freeze']
R['freeze']=sat(s1**2*c(F,'s',0)-s0*s1*c(F,'s',1)+s0**2*c(F,'s',2),GG)
assert all(x.degrees()[names.index('s')]==0 and x.degrees()[names.index('t')]==0 for x in R.values())
for j,X in R.items():print(j,X.degrees(),len(X.to_dict()),flush=True)
dump((names,GG.to_dict(),{i:x.to_dict() for i,x in R.items()},s1.to_dict(),s0.to_dict(),t1.to_dict(),t0.to_dict()),open('/tmp/mf25-resonance-p0-one-parameter-ts.pkl','wb'))
