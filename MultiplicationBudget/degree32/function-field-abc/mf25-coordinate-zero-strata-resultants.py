from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
D=load(open('/tmp/mf25-coordinate-zero-strata-scout.pkl','rb'))
O={}
for fixed,e in [('b','J'),('r','J'),('J','q'),('q','J')]:
 F={n:K.from_dict(P)for n,P in D[fixed].items()}
 res=[]
 for h,j in combinations(('19','18','15'),2):
  R=F[h].resultant(F[j],e);res.append(R)
  print(fixed,e,h,j,'resultant degrees',R.degrees(),flush=True)
 G=res[0].gcd(res[1]).gcd(res[2])
 print(fixed,'common',[(str(g)if g.total_degree()<16 else g.degrees(),m)for g,m in G.factor()[1]],flush=True)
 O[fixed]=(e,[R.to_dict()for R in res],G.to_dict())
dump(O,open('/tmp/mf25-coordinate-zero-strata-resultants.pkl','wb'))
