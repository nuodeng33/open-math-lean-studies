from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D,S,T=load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-chart.pkl','rb'))
F0,_,E0=load(open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-cubic.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','C','X','u'));A,C,X,u=K.gens()
F,E,S,H=map(K.from_dict,(F0,E0,S,D[0]))
while not E%u:E=E//u
def h0(P):return K.from_dict({(i,j,k,0):v for (i,j,k,l),v in P.to_dict().items()if not l})
R=H.resultant(S,'A');print('s0 A elimination degrees',R.degrees(),flush=True)
N=R.resultant(F,'X');assert N
while not N%u:N=N//u
G=E.gcd(N)
rel=(400*C*X-135*C+7776*X).resultant(16*X**3-40*X**2+35*X-10,'X')
rel=next(f for f,m in rel.factor()[1]if f.degrees()[1]==3)
print('s0 norm degree',N.degrees(),'common norm degree',G.degrees(),flush=True)
print('common norm at u0 gcd with C cubic',h0(G).gcd(rel).degrees(),'quotient at u0 gcd',h0(E//G).gcd(rel).degrees(),flush=True)
assert h0(G)%rel==0 and h0(E//G).gcd(rel).total_degree()==0
d=h0(H).derivative(0)
def sA(P,x):
 return K.from_dict({(0,j,k,l):sum(v*x**i for (i,a,b,c),v in P.to_dict().items()if (a,b,c)==(j,k,l))for i,j,k,l in P.to_dict()})
d=sA(d,fmpq(3,4))
D0=16*X**3-40*X**2+35*X-10
R0=400*C*X-135*C+7776*X
B=d.resultant(R0,'C')
print('H19 A derivative base nonzero at all cubic roots',B.gcd(D0).degrees(),flush=True)
assert B.gcd(D0).total_degree()==0
for P,var in [(F,2),(H,0)]:
 k=P.degrees()[var]
 X0=h0(K.from_dict({e[:var]+(0,)+e[var+1:]:v for e,v in P.to_dict().items()if e[var]==k}))
 assert X0
 print('leading coeff',[(str(g),m)for g,m in X0.factor()[1]],flush=True)
