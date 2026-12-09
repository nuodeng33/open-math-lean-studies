from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
V0,R0,G0=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
T0=next(P for P,m,i in parts if len(i)==3)
K=fmpq_mpoly_ctx.get(('b','r','J'))
rd=lambda P:K.from_dict({e[:3]:v for e,v in P.items()})
V=list(map(rd,V0));G,T=map(rd,(G0,T0))
def coeff(F,k):return K.from_dict({(b,r,0):v for (b,r,j),v in F.to_dict().items() if j==k})
for C,m in G.factor()[1]:
 print('component',C.degrees(),flush=True)
 for j,U in enumerate([*V[1:],T]):
  S=V[0].resultant(U,'J')
  print(j,'resultant vanishes over curve?',not S%C,flush=True)
 a2,a1,a0=[coeff(V[0],i) for i in (2,1,0)]
 E=a1*a1-4*a2*a0
 print('S0 coefficient losses',[not F%C for F in (a2,a1,a0)],'discriminant zero',not E%C,flush=True)
 for j,U in enumerate(V[1:]):
  d=U.degrees()[2]
  A=[coeff(U,i) for i in range(d+1)]
  while len(A)>=3:
   x=A[-1];s=len(A)-3
   A=[a2*y%C for y in A]
   for i,y in enumerate((a0,a1,a2)):A[s+i]=(A[s+i]-x*y)%C
   while A and not A[-1]:A.pop()
  print('row',j,'remaining degrees',[x.degrees() for x in A],flush=True)
