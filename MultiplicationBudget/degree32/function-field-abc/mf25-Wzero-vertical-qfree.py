"""Exact r support of places where all projected q coefficients disappear."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
names,P0,G0,Y=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
_,_,_,Z,F0=load(open(f'/tmp/mf25-resonance-active-Wzero-curve-check-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);P=K.from_dict(P0);F=K.from_dict(F0);G=K.from_dict(G0)
def c(x,j,k):return K.from_dict({a[:j]+(0,)+a[j+1:]:v for a,v in x.to_dict().items() if a[j]==k})
Y={n:K.from_dict(Y[n]) for n in (19,18,15)}
L=[X for n,z in Y.items() for j in range(z.degrees()[4]+1) if (X:=c(z,4,j))]
L.sort(key=lambda X: tuple(X.degrees()[1:]))
norms={}
output=[]
for i,(A,m) in enumerate(F.factor()[1]):
 if A.degrees()[2]==0:continue
 R=None;used=[]
 for j,X in enumerate(L):
  if j not in norms:
   norms[j]=P.resultant(X,'b')
  B=norms[j]
  assert B
  M=A.resultant(B,'g')
  if not M:continue
  R=M if R is None else R.gcd(M)
  used.append(j)
  print(free,A.degrees(),'q-coefficient',j,'r gcd',R.degrees(),flush=True)
  if R.total_degree()==0:break
 if R is None:
  print('all coefficient norms share the curve',i,flush=True);continue
 print('vertical r support',i,[(z.degrees(),m,str(z) if z.total_degree()<12 else '') for z,m in R.factor()[1]],flush=True)
 output.append((A.to_dict(),[L[j].to_dict() for j in used],R.to_dict()))
 dump((names,P.to_dict(),G.to_dict(),output),open(f'/tmp/mf25-Wzero-vertical-qfree-{free}.pkl','wb'))
