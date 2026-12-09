from pickle import load,dump
from flint import fmpq,ctx
from math import comb
ctx.threads=1
D=load(open('/tmp/mf25-tropical-ratio32-rescaled-h-chart.pkl','rb'));X={}
for n,(e,P) in D.items():
 A={}
 for(i,j,k,h),v in P.items():
  for a in range(i+1):
   for b in range(j+1):
    t=tuple(map(int,(-a,-h-e,-b,k)))
    A[t]=A.get(t,0)+v*comb(int(i),a)*comb(int(j),b)*fmpq(-5,18)**(i-a)*fmpq(1,36)**(j-b)
 X[n]={e:str(v)for e,v in A.items()if v}
 print(n,len(P),len(X[n]),flush=True)
dump(X,open('/tmp/mf25-tropical-ratio32-final-shift.pkl','wb'))
