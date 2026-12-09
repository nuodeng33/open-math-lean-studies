from pickle import load
from fractions import Fraction
from flint import fmpq_poly,ctx
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
V={j:rows[j] for j in (19,18,15)}
for k in (1,2):
 print('J rate',k,flush=True)
 for name,F in V.items():
  E={}
  for (b,r,J,_,q,*_),v in F.items():
   b,r,J,q=map(int,(b,r,J,q))
   i=r-k*J
   d=E.setdefault(q,(i,{}))
   if i>d[0]:E[q]=(i,{})
   if i==E[q][0]:E[q][1][b,J]=v
  crit=sorted({Fraction(i-j,u-v) for (u,(i,_)),(v,(j,_)) in combinations(E.items(),2) if Fraction(i-j,u-v)>0})
  samples=sorted(set(crit+[sum((a,b),Fraction(0))/2 for a,b in zip([Fraction(0)]+crit,crit)]+[max(crit,default=Fraction(0))+1]))
  D={}
  for l in samples:
   M=max(i-q*l for q,(i,p) in E.items())
   keys=tuple(q for q,(i,p) in sorted(E.items()) if i-q*l==M)
   D.setdefault(keys,[]).append(str(l))
  print(name,'pieces', [(q,l,[(i,sorted({b for b,J in E[i][1]}),sorted({J for b,J in E[i][1]})) for i in q]) for q,l in D.items()],flush=True)
