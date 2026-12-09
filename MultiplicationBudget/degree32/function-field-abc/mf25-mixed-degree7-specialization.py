"""Screen the simultaneous E23-pivot/intercept component in the original rows."""
from sympy import GF, QQ, Poly, symbols, factor_list
from sympy.polys.agca.extensions import FiniteExtension
from sympy.polys.rings import ring
import pickle
class Compat(pickle.Unpickler):
 def find_class(self,mod,name):
  if (mod,name)==('flint.types.fmpq','fmpq'):return QQ
  if (mod,name)==('flint.types.fmpz','fmpz'):return int
  return super().find_class(mod,name)
def load(tag):
 with open('/tmp/mf25-supra-mixed-pone-'+tag+'.pkl','rb') as f:return Compat(f).load()
G,_=load('common-component')
raw=load('finite-high')
guard,projected,Hp,Kp=load('finite-project')
bg,rg=symbols('b r')
fac=factor_list(sum((QQ.to_sympy(QQ(c))*bg**i*rg**j for (i,j),c in G.items()),0))[1]
pol=next(Poly(f,bg,rg,domain=QQ) for f,_ in fac if Poly(f,bg).degree()==7)
print('specializing irreducible double-degree',pol.degree(bg),pol.degree(rg),flush=True)
def coeff(B, k):
 return Poly.from_dict({(i,j):c for (i,j,q,t,f),c in B.items() if q==k and t==0 and f==0},(bg,rg),domain=QQ)
assert all(k[2]<=1 and k[3:]==(0,0) for k in [*Hp,*Kp])
result=coeff(Hp,1)*coeff(Kp,0)-coeff(Hp,0)*coeff(Kp,1)
assert result and result.rem(pol).is_zero
print('exact H,K resultant vanishes on degree-seven component',flush=True)
p=65537
def dg(F,n,m):
 return max((i for i,j,k in F if j==n and k==m),default=-100)
dt=max(dg(raw[17],0,0),0)
bound=max(dg(raw[23],0,1),dt+dg(raw[23],1,1))
print('raw upper bound for H q degree',bound,flush=True)
def rem(a,b):
 d=b.degree(); c=b.LC
 while a and a.degree()>=d:
  a-=T.ground_new(a.LC/c)*q**(a.degree()-d)*b
 return a
def gcd(a,b):
 while b:a,b=b,rem(a,b)
 return a
for r0 in (5,):
 m=Poly(pol.eval(rg,r0),bg,modulus=p)
 assert m.degree()==7 and m.is_irreducible
 L=FiniteExtension(m.monic()); T,q=ring('q',L)
 b0=L.convert(bg); B=[b0**i for i in range(100)];R=[pow(r0,i,p) for i in range(100)]
 def bv(d):
  out=L.zero
  for (i,j),c in d.items():
   n,d0=int(c.numerator),int(c.denominator)
   out+=B[i]*L.convert(n*pow(d0,-1,p)*R[j]%p)
  return out
 def rho(D):
  out={}
  for (i,j,k),(u,v) in D.items():
   den=bv(v)
   if not den:raise ZeroDivisionError
   kk=j,k
   out[kk]=out.get(kk,T.zero)+T.ground_new(bv(u)/den)*q**i
  return out
 assert bv({k[:2]:c for k,c in guard.items()})
 E={n:rho(D) for n,D in raw.items()}
 tp=E[17][1,0]; tc=E[17][0,0]
 assert tp
 U={n:[tp*E[n].get((0,j),T.zero)-tc*E[n].get((1,j),T.zero) for j in (0,1)] for n in (15,18,19,23)}
 K,H=U[23]
 gg=gcd(H,K)
 from itertools import combinations
 Z=gg
 for m,n in combinations((15,18,19),2):
  Z=gcd(Z,U[m][0]*U[n][1]-U[m][1]*U[n][0])
 print('r,p',r0,p,'b polynomial',L.modulus,'high23 degrees H,K',H.degree(),K.degree(),'gcd',gg.degree(),'surviving after original remaining rows',Z.degree(),flush=True)
 rows=[]; stable=False
 for n, d in projected.items():
  assert all(not (k[3] or k[4]) for k in d)
  coeff={}
  for (i,j,k,_,_),c in d.items():
   coeff.setdefault(k,{})[i,j]=c
  gg0=sum((T.ground_new(bv(cc))*q**k for k,cc in coeff.items()),T.zero)
  rows.append(gg0); stable |= gg0.degree()==max(coeff)
  print('projection n, generic bound, specialized degree',n,max(coeff),gg0.degree(),flush=True)
 P=rows[0]
 for row0 in rows[1:]:P=gcd(P,row0)
 print('specialized projected gcd degree',P.degree(),flush=True)
 assert Z.degree()==0 and H.degree()==bound and P.degree()==1 and stable
 
print("certificate finished",flush=True)
