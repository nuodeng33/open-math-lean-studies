from pickle import load
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
C,a,b,V=load(open('/tmp/mf25-resonance-infinity-J-only-rank-data.pkl','rb'))
r=fmpq(2,3)
def P(F):
 X={}
 for (i,j,*_),v in F.items():X[i]=X.get(i,0)+v*r**j
 return fmpq_poly([X.get(i,0) for i in range(1+max(X,default=-1))])
T=P(C)
for row in V:T=T.gcd(P(row[4]))
print('r=2/3 common rank-loss b polynomial',T,flush=True)
print('q reconstruction slope gcd',T.gcd(P(a)),flush=True)
F=fmpq_poly([-4,9,-6,3]);t=fmpq_poly([0,1])
def coeff(P):
 A={}
 for (i,j,*_),v in P.items():A.setdefault(i,{})[j]=v
 return [fmpq_poly([A.get(i,{}).get(j,0) for j in range(1+max(A.get(i,{}),default=0))])%F for i in range(1+max(A,default=-1))]
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def gcd(A,B):
 A,B=trim(A[:]),trim(B[:])
 while B:
  h,u,v=B[-1].xgcd(F);assert h==1
  B=[x*u%F for x in B]
  while len(A)>=len(B):
   m=A[-1];s=len(A)-len(B)
   for i,x in enumerate(B):A[s+i]=(A[s+i]-m*x)%F
   trim(A)
  A,B=B,A
 return A
T=U=coeff(C)
for row in V:T=gcd(T,coeff(row[4]))
Q=gcd(U,coeff(a))
b0=-t*t/2+2*t-fmpq(5,6)
from math import comb
for name,X in [('cubic rank',T),('cubic inverse',Q)]:
 d=len(X)-1
 assert d>=0
 u=X[-1]
 exact=all(not (X[i]-u*comb(d,i)*(-b0)**(d-i))%F for i in range(d))
 assert exact
 print(name,'degree',d,'all roots = true W-singular b' if d else 'no root',flush=True)
