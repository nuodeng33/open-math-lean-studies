from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
K=fmpq_mpoly_ctx.get(('L','M','q'))
D=load(open('/tmp/mf25-tropical-ratio32-rescaled-centers.pkl','rb'))['-1']
A,B,C,S=map(K.from_dict,D);q=K.gens()[2]
assert B%(q*q+1)==0
B=B//(q*q+1)
V=[S.resultant(H,'q')for H in (A,B,C)]
G=V[0].gcd(V[1]).gcd(V[2])
print('projected common curves other than even q^2+1',[(str(g)if g.total_degree()<12 else g.degrees(),m)for g,m in G.factor()[1]],flush=True)
U=[H//G for H in V]
print('norm residual degrees',[f.degrees()for f in U],flush=True)
R=U[0].resultant(U[1],'M').gcd(U[0].resultant(U[2],'M')).gcd(U[1].resultant(U[2],'M'))
print('off-curve L support',[(str(f)if f.total_degree()<10 else f.degrees(),m)for f,m in R.factor()[1]],flush=True)
dump(([A.to_dict(),B.to_dict(),C.to_dict(),S.to_dict()],G.to_dict(),R.to_dict()),open('/tmp/mf25-tropical-ratio32-qminus1-centers.pkl','wb'))
