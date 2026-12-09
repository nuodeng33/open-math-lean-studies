from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
V0,D0,G0=load(open('/tmp/mf25-resonance-infinity-J-only-centers.pkl','rb'))
R=load(open('/tmp/mf25-resonance-compact-infinity-leading.pkl','rb'))['J']
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','q'))
rd=lambda P:K.from_dict({e[:2]+(e[3],):v for e,v in P.items()})
T0=next(P for P,m,i in parts if len(i)==3)
d=max(e[2] for e in T0);T=rd({e:v for e,v in T0.items() if e[2]==d})
V=list(map(K.from_dict,V0));C=K.from_dict(G0)
def cf(F,k):return K.from_dict({(x,y,0):v for (x,y,q),v in F.to_dict().items() if q==k})
def ev(F,a,b):
 d=F.degrees()[2]
 return sum((cf(F,k)*(-b)**k*a**(d-k) for k in range(d+1)),K.constant(0))%C
assert V[0].degrees()[2]==1
a,b=cf(V[0],1)%C,cf(V[0],0)%C
print('q pivot mod C degrees',a.degrees(),b.degrees(),flush=True)
assert a
for j,F in [('leading '+str(i),F) for i,F in enumerate(V)]+[('T',T)]+[(i,rd(R[i]))for i in ('W','D','P','Q')]:
 E=ev(F,a,b);print(j,E.degrees(),len(E.to_dict()),flush=True)
dump((C.to_dict(),a.to_dict(),b.to_dict()),open('/tmp/mf25-resonance-infinity-J-only-guard-curve.pkl','wb'))
