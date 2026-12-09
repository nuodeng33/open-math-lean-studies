from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
from fractions import Fraction
from itertools import combinations
ctx.threads=1
D=load(open('/tmp/mf25-tropical-ratio32-A-shift.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','M','q','h'));V={}
for n,P in D.items():
 A={}
 for (i,j,k,l),v in P.items():
  e=(-i,-k,l,-i-j-k)
  A[e]=A.get(e,0)+fmpq(v)
 d=min(e[3]for e in A)
 V[n]=(d,K.from_dict({(i,j,k,l-d):v for(i,j,k,l),v in A.items()}))
 print(n,'monomial h-power',d,'degrees',V[n][1].degrees(),flush=True)
E={}
for n,(d,P) in V.items():
 D={}
 for (i,j,k,l),v in P.to_dict().items():D[int(k)]=min(int(l),D.get(int(k),10**6))
 E[n]=D
F=sorted({Fraction(j-i,a-b)for D in E.values()for (a,i),(b,j)in combinations(D.items(),2)})
def arg(D,v):
 h=min(i+a*v for a,i in D.items())
 return [a for a,i in D.items() if i+a*v==h]
F=[v for v in F if any(len(arg(D,v))>1 for D in E.values())];print('breakpoints',F,flush=True)
for x in sorted(F+[(a+b)/2 for a,b in zip([F[0]-2]+F,F+[F[-1]+2])]):
 print('q rate',x,flush=True)
 for n,(d,P) in V.items():
  U=K.from_dict({e[:3]+(0,):v for e,v in P.to_dict().items()if e[2]in arg(E[n],x)and e[3]==E[n][int(e[2])]})
  print(n,d+min(i+a*x for a,i in E[n].items()),[(str(f)if f.total_degree()<11 else f.degrees(),m)for f,m in U.factor()[1]],flush=True)
dump({n:(d,F.to_dict())for n,(d,F)in V.items()},open('/tmp/mf25-tropical-ratio32-rescaled-h-chart.pkl','wb'))
