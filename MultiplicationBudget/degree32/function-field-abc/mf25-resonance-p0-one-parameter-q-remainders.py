"""Reduce all q quartics by the exact quadratic, retaining all leading guards."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,guard0,S,*_=load(open('/tmp/mf25-resonance-p0-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
guard=K.from_dict(guard0)
V={n:K.from_dict(d) for n,d in S.items()}
q=K.gens()[names.index('q')];j=names.index('q')
def coef(x,e):
 return K.from_dict({k[:j]+(0,)+k[j+1:]:v for k,v in x.to_dict().items() if k[j]==e})
def sat(x,g):
 while x and (a:=x.gcd(g)).total_degree()>0:x=x//a
 return x
a=coef(V[19],2);assert a
G=guard*a
R={}
for i,X in V.items():
 if i==19:continue
 while X and X.degrees()[j]>1:
  k=X.degrees()[j]
  X=sat(a*X-coef(X,k)*q**(k-2)*V[19],G)
 R[i]=X
 print(i,X.degrees(),len(X.to_dict()),flush=True)
dump((names,G.to_dict(),V[19].to_dict(),{i:x.to_dict() for i,x in R.items()}),open('/tmp/mf25-resonance-p0-one-parameter-q-remainders.pkl','wb'))
