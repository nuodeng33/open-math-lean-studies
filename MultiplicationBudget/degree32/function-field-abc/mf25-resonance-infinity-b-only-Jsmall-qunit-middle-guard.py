from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D,S,T=load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-middle-chart.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','X','w','v'))
def tr(F):
 M=min(e[2]+e[3] for e in F)
 return K.from_dict({(i,j,u,u+v-M):q for (i,j,u,v),q in F.items()})
H=[tr(P)for P in D];S,T=map(tr,(S,T))
p=(fmpq(3,4),fmpq(27,80),fmpq(0),fmpq(0))
P=next(g for g,m in H[1].factor()[1]if not g(*p))
assert P.degrees()[1]==1
assert all(g(*p) for g,m in H[1].factor()[1] if g.degrees()[1]!=1)
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k) for k in range(d+1)),K.constant(0))
a,b=cf(P,1,1),cf(P,1,0);assert a(*p)
R=ev(H[0],1,a,b); E=ev(S,1,a,b);T0=ev(T,1,a,b)
G=R.gcd(E)
print('middle unit-q projected gcd',G.degrees(),'residual is unit',bool((R//G)(*p)),flush=True)
assert not G(*p) and (R//G)(*p)
