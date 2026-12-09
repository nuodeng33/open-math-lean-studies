from fractions import Fraction as F
from pickle import load,dump
from itertools import combinations
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
_,_,H,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','R','J','q'))
V=[K.from_dict({e[:3]+(e[4],):v for e,v in H[k].items()})for k in (19,18,15)]
W=[]
for P in V:
 E={}
 for (b,r,j,q),v in P.to_dict().items():E[int(b)]=max(int(r),E.get(int(b),-1))
 W.append(E)
def top(E,x):
 l=max(b*x+r for b,r in E.items())
 return frozenset((b,r)for b,r in E.items()if b*x+r==l)
br=sorted({F(s-r,b-c) for E in W for (b,r),(c,s) in combinations(E.items(),2)if F(s-r,b-c)>0})
br=[x for x in br if any(len(top(E,x))>1 for E in W)]
ext=[F(0)]+br+[max(br,default=F(0))+1]
S=sorted(br+[(a+b)/2 for a,b in zip(ext,ext[1:])])
print('exact positive b/r weight breakpoints',br,flush=True)
for x in S:
 print('ratio',str(x),'boundary' if x in br else 'representative open interval',flush=True)
 for i,P,E in zip((19,18,15),V,W):
  M=top(E,x)
  U=K.from_dict({e:v for e,v in P.to_dict().items()if e[:2]in M})
  print(i,[(str(f)if f.total_degree()<20 else f.degrees(),m)for f,m in U.factor()[1]],flush=True)
from flint import fmpq,fmpq_poly
for rate,vals in [(F(2),[fmpq(-1,6)]),(F(3),[fmpq(1,5),fmpq(-1,5)])]:
 for b in vals:
  A=fmpq_poly()
  for P,E in zip(V,W):
   D={}
   for e,v in P.to_dict().items():
    if e[:2]in top(E,rate):D[e[3]]=D.get(e[3],0)+v*b**e[0]
   X=fmpq_poly([D.get(k,0)for k in range(max(D,default=-1)+1)])
   A=A.gcd(X)
  print('ratio',str(rate),'B/R^ratio',b,'exact q factors',[(str(f),m)for f,m in A.numer().factor()[1]],flush=True)
