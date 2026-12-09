from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D,S,T=load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-chart.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','C','X','u'));A,C,X,u=K.gens()
H=list(map(K.from_dict,D));S,T=map(K.from_dict,(S,T))
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items()if e[j]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
def at(F):
 D={}
 for (i,j,k,l),v in F.to_dict().items():
  if l==0:D[0,j,k,0]=D.get((0,j,k,0),0)+v*fmpq(3,4)**i
 return K.from_dict(D)
core=next(f for f,m in H[1].factor()[1]if f.degrees()[2]==1)
a,b=cf(core,2,1),cf(core,2,0)
R=ev(H[0],2,a,b);E=ev(S,2,a,b);G=R.gcd(E)
U=at(R//G)
print('degrees of core X pivot, common eliminant, residual',a.degrees(),G.degrees(),U.degrees(),flush=True)
print('core X pivot at corner factors',[(str(f),m)for f,m in at(a).factor()[1]],flush=True)
print('residual at corner factors',[(str(f)if f.total_degree()<10 else str(f.degrees()),m)for f,m in U.factor()[1]]if U else 'identically zero',flush=True)
print('common factor vanishes along nominal support?',not at(G),flush=True)
from flint import fmpz
n=3615840**2-4*32075*60466176
print('residual C quadratic discriminant',n,'square?',bool(fmpz(n).is_square()),flush=True)
assert not fmpz(n).is_square()
