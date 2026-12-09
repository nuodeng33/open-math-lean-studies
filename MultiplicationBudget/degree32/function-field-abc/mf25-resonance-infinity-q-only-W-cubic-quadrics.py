"""Projection of the normal tangent conditions for a pole over the cubic W singularity."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
R0,W,D=load(open('/tmp/mf25-resonance-compact-W-cubic-normal-quadrics.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','J0','q','ratio'));r,J,q,z=K.gens()
C=sum((a*r**i for i,a in enumerate(R0)),K.constant(0))
rd=lambda x:K.from_dict({k+(0,):a for k,a in x.items()})
tops={'19':2,'18':4,'s0':1}
Qs={j:[K.from_dict({(k[0],k[1],0,0):a for k,a in x.items() if k[2]==tops[j]}) for x in D[j]] for j in tops}
print('leading q coefficient quadratic degrees',{j:[x.degrees() for x in q] for j,q in Qs.items()},flush=True)
Ps={j:sum((a*z**i for i,a in enumerate(Q)),K.constant(0)) for j,Q in Qs.items()}
S={}
for i,j in combinations(Ps,2):
 X=Ps[i].resultant(Ps[j],'ratio')%C
 Y=C.resultant(X,'r') if X else K.constant(0)
 print(i,j,'reduced resultant',X.degrees(),'norm factors',[(k.degrees(),e) for k,e in Y.factor()[1]] if Y else [],flush=True)
 S[i,j]=Y
G=next(iter(S.values()))
for P in S.values():G=G.gcd(P)
print('finite normal ratio base support',[(k.degrees(),e) for k,e in G.factor()[1]] if G else [],flush=True)
H={i:C.resultant(Q[2],'r') if Q[2] else K.constant(0) for i,Q in Qs.items()}
V=next(iter(H.values()))
for P in H.values():V=V.gcd(P)
print('pure r normal direction base support, gcd degree:',V.degrees(),[(k.degrees(),e) for k,e in V.factor()[1]] if V else [],flush=True)
dump((G.to_dict(),V.to_dict(),{n:q.to_dict() for n,q in Ps.items()}),open('/tmp/mf25-resonance-infinity-q-only-W-cubic-quadrics.pkl','wb'))
