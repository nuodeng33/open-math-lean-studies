from fractions import Fraction as F
from itertools import combinations
from pickle import load
from flint import fmpq_poly,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-ratio32-moving-W-envelope.pkl','rb'))
for case in ('Yzero','qzero'):
 E={}
 for n,X in D.items():
  E[n]={(d,q if case=='Yzero'else b):v for (a,b,q),(d,v) in X.items() if (b if case=='Yzero'else q)==0}
 assert all(E.values())
 knots=sorted({F(b-a,i-j)for R in E.values()for(a,i),(b,j)in combinations(R,2)if i!=j})
 Q=knots+[(u+v)/2 for u,v in zip(knots,knots[1:])]+[knots[0]-1,knots[-1]+1]
 maybe=[]
 for x in sorted(Q):
  RR={}
  for n,T in E.items():
   m=max(d+q*x for d,q in T)
   C={q:v for(d,q),v in T.items()if d+q*x==m}
   lo=min(C)
   RR[n]=m,fmpq_poly([C.get(i,0)for i in range(lo,max(C)+1)])
  d=sum(RR[n][0]for n in ('W','P','Q'))-2*RR['s0'][0]
  V=fmpq_poly()
  for n in ('19','18','15')+(('s0',)if d<=0 else ()):
   V=V.gcd(RR[n][1])
  if V.degree()>0:maybe.append((x,V))
 print(case,'candidate q/theta rates',maybe,flush=True)
 assert not maybe
