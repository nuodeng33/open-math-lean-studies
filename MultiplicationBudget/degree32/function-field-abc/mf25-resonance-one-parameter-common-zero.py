"""Local divisor diagnostic for a common zero of normalized f and s."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,W0,D0,V=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
G=K.from_dict(W0)*K.from_dict(D0)
def co(X,key,i):
 j=names.index(key)
 return K.from_dict({k[:j]+(0,)+k[j+1:]:a for k,a in X.to_dict().items() if k[j]==i})
def sat(f,g):
 while f and (s:=f.gcd(g)).total_degree()>0:f=f//s
 return f
R={n:co(K.from_dict(X),'s',0) for n,X in V.items()}
assert R['freeze'].degrees()[-1]<=0
j1,j0=co(R[17],'t',1),co(R[17],'t',0)
g=G*j1
D={n:sat(j1*co(R[n],'t',0)-j0*co(R[n],'t',1),g) for n in (23,19,18,15)}
D['freeze']=sat(R['freeze'],g)
a,b=co(D[23],'q',1),co(D[23],'q',0)
g*=a
Z={}
for i,X in D.items():
 if i==23:continue
 d=X.degrees()[names.index('q')]
 Z[i]=sat(sum((co(X,'q',z)*a**(d-z)*(-b)**z for z in range(d+1)),K.constant(0)),g)
 print(i,Z[i].degrees(),len(Z[i].to_dict()),flush=True)
dump((names,g.to_dict(),{n:X.to_dict() for n,X in Z.items()}),open('/tmp/mf25-resonance-one-parameter-common-zero.pkl','wb'))
