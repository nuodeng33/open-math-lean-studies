"""Exact residual r-norm computation (after verified guard-component removal)."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
S,_,_=load(open('/tmp/mf25-resonance-common-zero-curves.pkl','rb'))
M=fmpq_mpoly_ctx.get(('b','r'))
Z=[M.from_dict(x) for x in S]
P=Z[0]
Fs=P.factor()[1]
print('first reduced b/r factor profile',[(x.degrees(),m) for x,m in Fs],flush=True)
for i,(A,e) in enumerate(Fs):
 R=None
 for j,B in enumerate(Z[1:]):
  T=A.resultant(B,'b')
  assert T
  R=T if R is None else R.gcd(T)
  print('A factor and b-norm',i,j,T.degrees(),R.degrees(),flush=True)
 fac=R.factor()[1]
 print('exact r factors',[(p.degrees(),m,str(p) if p.total_degree()<10 else '') for p,m in fac],flush=True)
 dump((A.to_dict(),[w.to_dict() for w in Z[1:]],R.to_dict()),open(f'/tmp/mf25-resonance-common-zero-exact-norms-{i}.pkl','wb'))
