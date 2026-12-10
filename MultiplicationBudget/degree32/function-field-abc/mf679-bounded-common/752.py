import pickle
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf750-wall-bounded-k-resultants.pkl','rb') as f:
 T=[C.from_dict(d) for d in pickle.load(f)]
G,cg,*R=T
print('common intersect actual guard',G.gcd(cg).degrees(),flush=True)
for f,e in cg.factor()[1]:
 print('common plane irreducible',f.degrees(),e,'actually divides guard?',G.gcd(f)==f or G.gcd(f).degrees()==f.degrees(),flush=True)
assert all(G.gcd(f).degrees()==f.degrees() for f,e in cg.factor()[1] if f.degrees()==(3,1,0))
