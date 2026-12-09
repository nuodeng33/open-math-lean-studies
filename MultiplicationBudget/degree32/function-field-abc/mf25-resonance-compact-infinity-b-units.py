from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
B=load(open('/tmp/mf25-resonance-compact-infinity-leading.pkl','rb'))
K=fmpq_mpoly_ctx.get(('r','J','q'))
rd=lambda E:K.from_dict({e[1:]:v for e,v in E.items()})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree():F=F//d
 return F
r,J,q=K.gens()
H=[sat(rd(B['b'][k]),J*q) for k in ('19','18','15')]
assert H[0].degrees()==(1,0,0) and not H[0](fmpq(2,3),1,1)
T=[]
for F in H[1:]:
 D={}
 for (i,j,k),v in F.to_dict().items():D[0,j,k]=D.get((0,j,k),0)+v*fmpq(2,3)**i
 T.append(K.from_dict(D))
print('b-only, r=2/3, evaluated high rows 18 and 15 with q,J unit:',*[str(t) for t in T],flush=True)
Z=T[0].gcd(T[1])
print('their gcd:',Z,flush=True)
