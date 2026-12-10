import pickle
from flint import fmpq_poly as P, fmpq
Ps,G,R,F=pickle.load(open('mf778-d0-d1-off-common-resultant.pkl','rb'))
from flint import fmpz_mpoly_ctx
C=fmpz_mpoly_ctx.get(('r','b'))
H=next(x for x,e in C.from_dict(R).factor()[1] if x.degrees()[0]==7)
T=P([fmpq(H.to_dict().get((i,0),0)) for i in range(8)])
t=P([0,1]);b=3*t-2;z=P([])
D=pickle.load(open('mf772-bounded-low-cramer-minors.pkl','rb'))
def c(E,n):return sum((fmpq(c)*t**i*b**j for (i,j,k),c in E.items() if k==n),z)%T
N,Dd=-c(D[0],0),c(D[0],1)
assert Dd
G,A,_=Dd.xgcd(T)
assert G==P([1]); K=N*A%T
for j,E in enumerate(D[:4]):
 U=sum((c(E,n)*K**n for n in range(5)),z)%T
 assert bool(U)==(j>=2)
 print('minor',j,'nonzero',bool(U),flush=True)
print('k residue degree',K.degree(),flush=True)
