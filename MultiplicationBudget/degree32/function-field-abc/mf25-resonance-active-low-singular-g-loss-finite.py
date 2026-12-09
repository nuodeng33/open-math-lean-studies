"""Necessary r supports for q-free and all-g-free remaining cases."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
names,G,C,P=load(open('/tmp/mf25-resonance-active-low-singular-g-loss-strata.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
g=K.from_dict(G)
C,P=[list(map(K.from_dict,L)) for L in (C,P)]
def sat(X,D):
 while X and (d:=X.gcd(D)).total_degree()>0:X=X//d
 return X
def profile(X):return [(z.degrees(),m,str(z) if z.total_degree()<12 else '') for z,m in X.factor()[1]]
def norm(label,forms):
 forms=sorted(forms,key=lambda x:tuple(x.degrees()))
 A=forms[0]
 assert A.degrees()[4]==0
 R=None
 for F in forms[1:]:
  z=sat(A.resultant(F,'b'),g)
  if not z:continue
  R=z if R is None else R.gcd(z)
  print(label,'r norm',F.degrees(),R.degrees(),flush=True)
  if R.total_degree()==0:break
 assert R
 print(label,'r factors',profile(R),flush=True)
 dump((A.to_dict(),g.to_dict(),{j:x.to_dict() for j,x in enumerate(forms[1:])},R.to_dict()),open(f'/tmp/mf25-resonance-active-low-singular-{label}-finite.pkl','wb'))
norm('q-free',C)
N=[]
P.sort(key=lambda x:(x.degrees()[4],x.total_degree()))
for A in P[:2]:
 for B in P:
  if A==B:continue
  X=sat(A.resultant(B,'q'),g)
  if X:N.append(X)
  print('g-free q norm',A.degrees(),B.degrees(),X.degrees(),flush=True)
norm('g-free',N)
