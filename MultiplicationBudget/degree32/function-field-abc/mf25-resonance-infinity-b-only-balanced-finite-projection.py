from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,ctx
from itertools import combinations
ctx.threads=1
V0,D0,G0=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-centers.pkl','rb'))
K=fmpq_mpoly_ctx.get(('U','r'))
rd=lambda P:K.from_dict({(e[1],e[0]):v for e,v in P.items()})
G=rd(G0);U=[rd(X)//G for X in D0]
print('off-component residual input degrees',[x.degrees() for x in U],flush=True)
A=U[0].resultant(U[1],'U')
assert A
f=A.to_dict()
R=fmpq_poly([f.get((0,j),0) for j in range(A.degrees()[1]+1)])
S=[(list(P),P.degree()) for P,m in (R//R.gcd(R.derivative())).numer().factor()[1]]
print('exact first norm',A.degrees(),'support',[d for P,d in S],flush=True)
for p in (65537,65539):
 Z=fmpz_mod_poly_ctx(p);M=nmod_mpoly_ctx.get(('U','r'),p)
 def cv(v):return int(v)%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
 C=[M.from_dict({e:cv(v) for e,v in x.to_dict().items()}) for x in U]
 T=C[0].resultant(C[2],'U').gcd(C[1].resultant(C[2],'U'))
 Q=Z([int(T[(0,j)]) for j in range(T.degrees()[1]+1)])
 S=[(P,d) for P,d in S if Z(P).degree()!=d or not Q%Z(P)]
 print('remaining exact possible degrees after good-place degree-preserving pruning',p,[d for P,d in S],flush=True)
dump((G.to_dict(),[X.to_dict() for X in U],S),open('/tmp/mf25-resonance-infinity-b-only-balanced-finite-projection.pkl','wb'))
