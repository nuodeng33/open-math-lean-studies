from pickle import load,dump
from sympy import symbols,Poly,QQ,CRootOf
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,nmod_poly,ctx
from itertools import combinations
ctx.threads=1
r,b=symbols('r b')
ns,FIB=load(open('/tmp/mf25-generic-lost-s23-finite-plane.pkl','rb'))
_,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);W=K.from_dict(W)
def c(P,i):
 j=ns.index('J0');return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in P.to_dict().items()if e[j]==i})
def sat(P,G):
 while P and (C:=P.gcd(G)).total_degree()>0:P=P//C
 return P
Y=K.from_dict(D[0][0]);F=[sat(c(Y,j),W)for j in range(3)]
R=K.constant(0)
for A,B in combinations(F,2):R=R.gcd(A.resultant(B,'b'))
C=next(C for C,_ in R.factor()[1] if C.total_degree()==35)
cp=Poly.from_dict({(e[1],):QQ(str(v))for e,v in C.to_dict().items()},r,domain=QQ)
Kq=QQ.algebraic_field(CRootOf(cp.as_expr(),r,0))
def ev(F):
 T={}
 for e,v in F.to_dict().items():
  assert not any(e[2:]);T.setdefault(e[0],{})[e[1]]=QQ(str(v))
 return Poly.from_dict({(i,):Kq(Poly.from_dict({(j,):x for j,x in p.items()},r,domain=QQ).rem(cp).all_coeffs())for i,p in T.items()},b,domain=Kq)
Q=[ev(A)for A in F];H=Q[0].gcd(Q[1]).gcd(Q[2]).monic()
assert H.degree()==1
print('free J r35 gcd linear, stored',flush=True)
LC=list(reversed(H.rep.to_list()[-1].to_list()))
Z= -K.from_dict({(0,j,0,0,0,0,0):fmpq(str(v)) for j,v in enumerate(LC)})
def dense(F):
 E={}
 for e,c in F.to_dict().items():
  non=e[:1]+e[2:]
  U=E.setdefault(non,fmpq_poly([0]))
  U[e[1]]=c
 return E
C0=next(iter(dense(C).values()))
Z0=next(iter(dense(Z).values()))
powers=[fmpq_poly([1])]
def divbase(F):
 out={}
 for (b,*e),P in dense(F).items():
  while len(powers)<=b:powers.append((powers[-1]*Z0)%C0)
  u=tuple(e);out[u]=(out.get(u,fmpq_poly([0]))+P*powers[b])%C0
 return K.from_dict({(0,j,*e):v for e,P in out.items()for j,v in enumerate(P)if v})
for i,V in zip(range(3),FIB[0][0]):
 print('mode0 const J r35: known b rational root test',i,not divbase(K.from_dict(V)),flush=True)
for n,(Y0,P,Dets,G) in D.items():
 print('mode',n,'Y after known b is zero',not divbase(K.from_dict(Y0)),flush=True)
 for i,T in enumerate(Dets):
  U=divbase(K.from_dict(T));print('mode',n,'s determinant after known b',i,U.degrees()[2] if U else None,flush=True)
 print('mode',n,'guard after known b',not divbase(K.from_dict(G)),flush=True)
dump((ns,C.to_dict(),Z.to_dict()),open('/tmp/mf25-generic-lost-s23-r35.pkl','wb'))
def vmod(c,p):
 return (int(c.numerator)%p)*pow(int(c.denominator)%p,-1,p)%p
Plist=[{e[0]:T%C0 for e,T in dense(K.from_dict(V)).items()}for V in FIB[0][0]]
Pdeg=[max(e for e,t in V.items()if t)for V in Plist]
from sympy import nextprime
best=10**6
for k in range(40):
 p=int(nextprime(65520+100*k))
 try:
  Cm=nmod_poly([vmod(c,p)for c in C0],p)
  if Cm.degree()!=35:continue
  for rho,_ in Cm.roots():
   rho=int(rho)
   if not Cm.derivative()(rho):continue
   V=[nmod_poly([sum(vmod(c,p)*pow(rho,j,p)for j,c in enumerate(A.get(i,[]))) % p for i in range(d+1)],p)for A,d in zip(Plist,Pdeg)]
   if [F.degree()for F in V]!=Pdeg:continue
   H=V[0].gcd(V[1]).gcd(V[2])
   if H.degree()<best:
    best=H.degree();print('modular degree bound',p,rho,Pdeg,H,flush=True)
 except (ValueError,ZeroDivisionError):continue
multiplicities=[]
for F in FIB[0][0]:
 T=K.from_dict(F);m=0
 while T and not divbase(T):T=T.derivative(0);m+=1
 multiplicities.append(m)
print('exact b multiplicities',multiplicities,'bound',best,flush=True)
assert best==2 and min(multiplicities)==2
_,O=load(open('/tmp/mf25-generic-lost-s23-odd-constantJ.pkl','rb'))
J=symbols('J')
def evJ(F):
 D={}
 for e,T in dense(divbase(F)).items():
  assert e[0]==0 and not any(e[2:])
  D[(e[1],)]=Kq([QQ(str(T[j])) for j in reversed(range(T.degree()+1))])
 return Poly.from_dict(D,J,domain=Kq)
V=[evJ(K.from_dict(F))for F in O[0][2]]
H=V[0].gcd(V[1]).gcd(V[2]).monic()
G=evJ(K.from_dict(D[0][3]))
print('r35 constant J exact gcd degree',H.degree(),'guard zero',G.rem(H).is_zero if H else None,flush=True)
assert H and (H.degree()==0 or G.rem(H).is_zero)
