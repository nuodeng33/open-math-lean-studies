import pickle
from math import lcm
from flint import fmpq_mpoly_ctx,fmpz_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('r','b'));IC=fmpz_mpoly_ctx.get(('r','b'))
Ds=pickle.load(open('mf772-bounded-low-cramer-minors.pkl','rb'))
Z=Ds[0]
def co(D,i):return C.from_dict({(e,j):fmpq(c) for (e,j,k),c in D.items() if k==i})
def zi(P):
 d=lcm(*(int(c.q) for c in P.to_dict().values()));return IC.from_dict({u:int(d*c) for u,c in P.to_dict().items()})
N=co(Z,0);D=co(Z,1);A=co(Ds[-1],0)
assert D.gcd(N).total_degree()==0
R=zi(N).resultant(zi(D),'b')
assert R
assert sorted(g.degrees()[0] for g,m in R.factor()[1])==[1,1,2,2,9,23]
print("D0 k-slope-zero necessary r factors",[(g.degrees(),m) for g,m in R.factor()[1]],flush=True)
with open('mf789-d0-k-slope-zero-projection.pkl','wb') as f:
 pickle.dump(([zi(P).to_dict() for P in (N,D)],zi(A).to_dict(),R.to_dict()),f)
