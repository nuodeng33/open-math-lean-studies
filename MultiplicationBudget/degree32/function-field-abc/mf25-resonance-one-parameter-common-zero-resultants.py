"""Algebraic support for f=s=0, using f as a quadratic in J0."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,guard,X=load(open('/tmp/mf25-resonance-one-parameter-common-zero.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J0'))
def rd(d):return K.from_dict({k[:3]:v for k,v in d.items()})
G=rd(guard)
def co(x,e):
 return K.from_dict({(k[0],k[1],0):a for k,a in x.to_dict().items() if k[2]==e})
def sat(x,g):
 while x and (f:=x.gcd(g)).total_degree()>0:x=x//f
 return x
Z={i:rd(f) for i,f in X.items()}
T=Z.pop('freeze');a=co(T,2)
print('freeze factors',[(q.degrees(),m) for q,m in T.factor()[1]],flush=True)
assert a
D=G*a;j=K.gens()[2]
Y={}
for n,v in Z.items():
 while v and v.degrees()[2]>1:
  k=v.degrees()[2]
  v=sat(a*v-co(v,k)*j**(k-2)*T,D)
 Y[n]=v
 print('remaining linear',n,v.degrees(),len(v.to_dict()),flush=True)
m,n=Y[19],Y[18]
u=co(m,1);v=co(m,0)
R1=sat(T.resultant(m,'J0'),D)
R2=sat(u*co(n,0)-v*co(n,1),D)
R3=sat(u*co(Y[15],0)-v*co(Y[15],1),D)
print('common zero b/r constraints',[(x.degrees(),len(x.to_dict())) for x in (R1,R2,R3)],flush=True)
dump((D.to_dict(),T.to_dict(),{i:x.to_dict() for i,x in Y.items()},(u*D).to_dict(),[x.to_dict() for x in (R1,R2,R3)]),
open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','wb'))
