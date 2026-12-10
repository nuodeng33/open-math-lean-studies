import pickle
from math import lcm
from functools import reduce
from flint import fmpz_mpoly_ctx,fmpq,nmod_poly
from sympy import Poly,QQ,Rational,primerange,symbols
C=fmpz_mpoly_ctx.get(('r','b','k'))
with open('mf750-wall-bounded-k-resultants.pkl','rb') as o:T=[C.from_dict(d) for d in pickle.load(o)]
G,H,*W=T
with open('mf757-wall-bounded-off-common.pkl','rb') as o:U=pickle.load(o)
with open('mf749-wall-bounded-exact-projection.pkl','rb') as o:P,GG=pickle.load(o)
r,b,k=symbols('r b k')
def poly(u,vs):
 pp=u.to_dict()
 return Poly.from_dict({ij[:len(vs)]:int(c) for ij,c in pp.items()},*vs,domain=QQ)
def rem(a,g):
 while a and (w:=a.gcd(g)).degree()>0:a=a.exquo(w)
 return a
for fd,rd in U:
 F=C.from_dict(fd);R=C.from_dict(rd)
 Q=[F,W[1]//H,W[2]//H]
 for q,e in R.factor()[1]:
  deg=q.degrees()[0]
  if deg%2==0:continue
  print('bounded off-common odd r degree',deg,flush=True)
  if deg==1:
   rr=poly(q,(r,));rho=-rr.nth(0)/rr.nth(1)
   def ev(f):return Poly(poly(f,(r,b)).as_expr().subs(r,rho),b,domain=QQ)
   X=reduce(lambda a,b:a.gcd(b),map(ev,Q))
   X=rem(X,ev(H));print('off-common odd rational r and guarded b gcd',rho,X.as_expr(),flush=True)
   assert rho==Rational(1,3) and X.degree()==1
   for b0,m0 in X.factor_list()[1]:
    if b0.degree()!=1:
      print('off-common odd rational r other b factor',b0.degree(),m0,flush=True)
      continue
    beta=-b0.nth(0)/b0.nth(1)
    def kv(a):
     return Poly.from_dict({(t,):sum(Rational(c)*rho**int(i)*beta**int(j) for (i,j,k),c in a.items() if k==t) for t in range(20)},k,domain=QQ)
    K=reduce(lambda a,b:a.gcd(b),map(kv,P));K=rem(K,kv(GG))
    assert beta==Rational(1,3) and K.degree()==0
    print('off-common odd rational r,b and guarded k gcd',rho,beta,K.as_expr(),flush=True)
