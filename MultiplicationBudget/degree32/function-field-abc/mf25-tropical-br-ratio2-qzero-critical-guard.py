from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-qzero-critical.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'));B,U,u,v=K.gens()
F={n:K.from_dict(P)for n,P in D.items()}
p=(fmpq(-1,6),fmpq(-64,27),fmpq(0),fmpq(-1,24))
def cf(F):return K.from_dict({e:c for e,c in F.to_dict().items()if not e[2]})
S,T=F['S'],F['T'];A,L=cf(S),cf(T);G=A.gcd(L)
D1,D2=L//G,A//G
Q=D1*S-D2*T
k=0
while not Q%u:Q=Q//u;k+=1
print('S,T repivot','mod u powers',k,'multipliers',D1(*p),D2(*p),flush=True)
print('quotient value and gradient',Q(*p),[Q.derivative(i)(*p)for i in range(4)],flush=True)
for n,R in [('S',S),('T',T)]:
 z0=R.derivative(0)(*p)*Q.derivative(2)(*p)-R.derivative(2)(*p)*Q.derivative(0)(*p)
 print('rank for',n,'and quotient',bool(z0),flush=True)
dump((S.to_dict(),T.to_dict(),Q.to_dict()),open('/tmp/mf25-tropical-br-ratio2-qzero-critical-guard.pkl','wb'))
