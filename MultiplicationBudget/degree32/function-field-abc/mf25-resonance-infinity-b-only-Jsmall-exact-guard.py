from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
K=fmpq_mpoly_ctx.get(('A','C','u','v'))
V=[K.from_dict(P)for e,P in load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-resonance.pkl','rb'))]
def cf(F,k):return K.from_dict({(0,j,u,v):w for (i,j,u,v),w in F.to_dict().items() if i==k})
def ev(F,a,b):
 d=F.degrees()[0]
 return sum((cf(F,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
p=(fmpq(3,4),fmpq(288,5),fmpq(0),fmpq(0))
H1=V[0];H2=next(P for P,m in V[1].factor()[1]if P.degrees()[0]==2)
assert all(P(*p) for P,m in V[1].factor()[1] if P.degrees()[0]==0)
N=cf(H2,2)*H1-cf(H1,2)*H2
a,b=cf(N,1),cf(N,0);assert a(*p) and N.degrees()[0]==1
R=ev(H2,a,b); print('exact A elimination quotient degrees',R.degrees(),flush=True)
E=ev(V[6],a,b)
G=R.gcd(E)
print('common s0 eliminant, residual values at corner',G.degrees(),G(*p),(R//G)(*p),flush=True)
assert not G(*p) and (R//G)(*p)
dump((a.to_dict(),b.to_dict(),R.to_dict(),G.to_dict()),open('/tmp/mf25-resonance-infinity-b-only-Jsmall-exact-guard.pkl','wb'))
