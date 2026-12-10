import pickle
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('r','b'))
U,G,_=pickle.load(open('mf776-d0-and-d1-zero.pkl','rb'))
A,B=map(C.from_dict,U);F=A.gcd(B)
assert F.degrees()==(11,6)
R=(A//F).resultant(B//F,'b')
assert R
assert sorted((f.degrees()[0],e) for f,e in R.factor()[1])==[(2,2),(7,1)]
print('off rank-loss curve r necessary degrees',[(f.degrees(),m) for f,m in R.factor()[1]],flush=True)
with open('mf778-d0-d1-off-common-resultant.pkl','wb') as f:
 pickle.dump(([p.to_dict() for p in (A//F,B//F)],G,R.to_dict(),F.to_dict()),f)
