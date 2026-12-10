import pickle
from pathlib import Path
from flint import fmpz_mpoly_ctx
from itertools import combinations
C=fmpz_mpoly_ctx.get(('r','h'))
for it in (0,1):
 p=Path('mf769-low5-singular-t'+str(it)+'-projection.pkl')
 assert p.exists()
 P,G=pickle.loads(p.read_bytes())
 P=list(map(C.from_dict,P));G=C.from_dict(G)
 assert len(P)>=2
 P.sort(key=lambda f:(f.degrees()[1],f.total_degree()))
 L=P[0]
 Q=C.constant(0)
 for R in P[1:]:
  S=L.resultant(R,'h')
  if S:
   Q=Q.gcd(S)
   print('branch',it,'lowest h degree',L.degrees(),'partial r factor degrees',[(g.total_degree(),e) for g,e in Q.factor()[1]],flush=True)
   if Q.total_degree()==0:break
 if not Q:
  print('branch',it,'failed univariate projection: exact 2-form gcd',[(f.degrees(),e) for f,e in L.factor()[1]],flush=True)
 with open('mf770-low5-singular-t'+str(it)+'-resultants.pkl','wb') as f:
  pickle.dump(([p.to_dict() for p in P],G.to_dict(),Q.to_dict()),f)
