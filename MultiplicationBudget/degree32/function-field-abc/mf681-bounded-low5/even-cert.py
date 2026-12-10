import pickle
from pathlib import Path
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('r','h'));r,h=C.gens()
K=(r+1)*(3*r**3-6*r**2+9*r-4)
for it in (0,1):
 p=Path('mf770-low5-singular-t'+str(it)+'-resultants.pkl')
 P,G,Q=pickle.loads(p.read_bytes())
 Q=C.from_dict(Q)
 assert Q and Q.degrees()[1]==0
 fs=Q.factor()[1]
 assert sorted((f.total_degree(),m) for f,m in fs)==([(1,8),(3,8),(20,2)] if it==0 else [(1,2),(3,2)])
 print('pivot',it,'degrees',sorted((f.total_degree(),m) for f,m in fs),flush=True)
 for f,m in fs:
  if f.total_degree()%2:
   assert K.gcd(f).total_degree()==f.total_degree()
   print('odd factor is excluded by exact k guard',f,flush=True)
print('ONLY_EVEN_R_OR_GUARD_FOR_LOW5_H_ZERO',flush=True)
