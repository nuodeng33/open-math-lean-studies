import pickle
from math import lcm
from flint import fmpz_mpoly_ctx,fmpq
C=fmpz_mpoly_ctx.get(('r','b','k'));r,b,k=C.gens()
B=r*0+1
with open('mf749-wall-bounded-exact-projection.pkl','rb') as o: P,G=pickle.load(o)
def cv(v):
 t={j:fmpq(c) for j,c in v.items()}
 d=lcm(*(int(c.q) for c in t.values()))
 return C.from_dict({j:int(c*d) for j,c in t.items()})
def info(p):return (p.degrees(),p.total_degree(),len(p.to_dict()))
Y=[cv(z) for z in P]; G=cv(G)
print('starting bounded exact k resultants',list(map(info,Y)),flush=True)
Q=[]
for j in range(1,4):
 z=Y[0].resultant(Y[j],'k')
 if z:
    print('bounded k projection',j,info(z),flush=True)
    Q.append(z)
 else: print('bounded k projection is identically zero',j,flush=True)
if not Q:raise RuntimeError('no nonzero projections')
g=Q[0]
for f0 in Q[1:]:g=g.gcd(f0)
print('bounded common k projection degrees',info(g),flush=True)
if g.total_degree()>0: print('bounded common k projection factors',[(info(f),e) for f,e in g.factor()[1]],flush=True)
assert len(Q)==3
assert sorted((f.degrees(),e) for f,e in g.factor()[1])==[((3,1,0),8),((11,6,0),2)]
objs=[G,g,*Q]
for j,f0 in enumerate(Q):
 f0=f0//g
 objs.append(f0)
 print('bounded divided k projection',j,info(f0),flush=True)
with open('mf750-wall-bounded-k-resultants.pkl','wb') as f:
 pickle.dump([z.to_dict() for z in objs],f)
