from pickle import load,dump
from flint import fmpq,ctx
from math import comb
ctx.threads=1
V=load(open('/tmp/mf25-tropical-ratio32-shift.pkl','rb'));D={}
for n,P in V.items():
 R={}
 for (i,j,k,l),s in P.items():
  v=fmpq(s)
  for d in range(k+1):
   e=(i,j-3*k,-d,l)
   R[e]=R.get(e,0)+v*comb(k,d)*fmpq(1,192)**(k-d)
 D[n]={e:str(v)for e,v in R.items()if v}
 print(n,len(P),len(D[n]),flush=True)
dump(D,open('/tmp/mf25-tropical-ratio32-A-shift.pkl','wb'))
