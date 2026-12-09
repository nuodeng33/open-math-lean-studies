from pickle import load
from sympy import symbols,Poly,QQ,CRootOf
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
import signal
ctx.threads=1
r,b=symbols('r b')
ns,FIB=load(open('/tmp/mf25-generic-lost-s23-finite-plane.pkl','rb'))
_,Y=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
_,p0,*_=load(open('/tmp/mf25-generic-lost-s23-both-q.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);W=K.from_dict(W)
def c(P,i):
 j=ns.index('J0');return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
class Cut(Exception):pass
def alarm(*_):raise Cut()
signal.signal(signal.SIGALRM,alarm)
def test(tag,vec,res,G=W):
 for C,_ in res.factor()[1]:
  d=C.total_degree()
  if d%2==0:continue
  try:
   signal.alarm(30)
   Cp=Poly.from_dict({(e[1],):QQ(str(w))for e,w in C.to_dict().items()},r,domain=QQ)
   A=QQ if d==1 else QQ.algebraic_field(CRootOf(Cp.as_expr(),r,0));cache={}
   def ev(X):
    V={}
    for e,v in X.to_dict().items():
     assert not any(e[2:])
     V.setdefault(e[0],{})[e[1]]=QQ(str(v))
    Z={}
    for i,p in V.items():
     U=Poly.from_dict({(j,):x for j,x in p.items()},r,domain=QQ).rem(Cp)
     Z[i,]=QQ(str(U.as_expr())) if d==1 else A(U.all_coeffs())
    return Poly.from_dict(Z,b,domain=A)
   T=None
   for X in vec:
    Q=ev(X);T=Q if T is None else T.gcd(Q)
    if T.degree()==0:break
   print(tag,d,'joint b gcd',T.degree(),'guard zero',ev(G).rem(T).is_zero if T else None,flush=True)
   if T and T.degree()<=3 and d<5:print(T.monic().as_expr(),flush=True)
  except Cut:print(tag,d,'time cap',flush=True)
  finally:signal.alarm(0)
for n,(V,R) in FIB.items():test(('J const',n),[K.from_dict(f)for f in V],K.from_dict(R))
for n in (0,1,'both'):
 PP=[K.from_dict(Y[n][0])]if n!='both'else [K.from_dict(z)for z in p0]
 P=[sat(c(U,i),W)for U in PP for i in range(U.degrees()[2]+1)];P=[U for U in P if U]
 R=K.constant(0)
 for X,Z in combinations(P,2):R=R.gcd(X.resultant(Z,'b'))
 test(('free J',n),P,R)
ns,BL,PP,R=load(open('/tmp/mf25-generic-lost-s23-both-q-linear.pkl','rb'))
for i,(V,G,R0)in BL.items():test(('both q lost',i),[K.from_dict(x)for x in V],K.from_dict(R0),K.from_dict(G))
test(('both q and J pivots lost','-'),[K.from_dict(x)for x in PP],K.from_dict(R))
