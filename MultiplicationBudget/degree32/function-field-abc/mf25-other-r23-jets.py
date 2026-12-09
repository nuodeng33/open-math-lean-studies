from pickle import load
from flint import fmpq,fmpq_mpoly_ctx
from itertools import combinations
V=fmpq_mpoly_ctx.get(('r','h','u','k'));r,h,u,k=V.gens()
p=fmpq(2,3),0,0,0
D=load(open('/tmp/mf25-other-r23-charts.pkl','rb'))
for g,F in D.items():
 print('chart',g,flush=True)
 def ev(P):
  if g!='14':return V.constant(P(*p))
  Z={}
  for (i,a,b,c),w in P.to_dict().items():
   if not(a or c):Z[0,0,b,0]=Z.get((0,0,b,0),0)+w*p[0]**i
  return V.from_dict(Z)
 def fac(P):return (str(P.factor()[0]),[(str(x),d)for x,d in P.factor()[1]])if P else 'zero'
 Z={n:V.from_dict(P)for n,(sh,P)in F.items()}
 J={n:[ev(P.derivative(i))for i in range(4)]for n,P in Z.items()}
 for n,row in J.items():print(n,[fac(p)for p in row],flush=True)
 for A,B in combinations(('19','18','15','s0','guard'),2):
  print('normal pair',A,B,[fac(J[A][0]*J[B][k]-J[A][k]*J[B][0])for k in(1,2,3) if k!=2 or g!='14'],flush=True)
