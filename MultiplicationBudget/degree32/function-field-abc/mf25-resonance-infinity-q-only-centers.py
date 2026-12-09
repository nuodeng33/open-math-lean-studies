from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
R=load(open('/tmp/mf25-resonance-compact-infinity-leading.pkl','rb'))['q']
K=fmpq_mpoly_ctx.get(('b','r','J'))
rd=lambda D:K.from_dict({e[:3]:v for e,v in D.items()})
V=[rd(R[k]) for k in ['s0','19','18','15']]
# q-only poles of tau require all these center polynomials to vanish:
# W bounded; P,Q at most linear in q; a unit s0 q coefficient yields no pole.
D=[]
for j in (1,2,3):
 T=V[0].resultant(V[j],'J')
 print(j,'J resultant degrees',T.degrees(),flush=True)
 D.append(T)
G=D[0].gcd(D[1]).gcd(D[2])
for g,m in G.factor()[1]:
 print('J-projected common curve',g.degrees(),m,str(g) if g.total_degree()<8 else '',flush=True)
dump(([f.to_dict() for f in V],[x.to_dict() for x in D],G.to_dict()),open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','wb'))
