"""Small exact b projection once frozen weak-even compatibility is cubic in b."""
from pathlib import Path
from itertools import combinations
from pickle import dump
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,ctx
ctx.threads=1
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
Z0=(x**27).rem(d)
A=[[m[k][3],m[k][4],-(coef(Z0,n)- (C8 if n==3 else K.zero))] for k,n in zip((2,3,4),(11,7,3))]
def det(A):
 return A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0])
C0=det(A)
rank=A[0][0]*A[1][1]-A[0][1]*A[1][0]
u=(A[0][2]*A[1][1]-A[0][1]*A[1][2])/rank
v=(A[0][0]*A[1][2]-A[0][2]*A[1][0])/rank
T,q,t=ring('q,t',K)
def l(d):return T.ground_new(d)
D={(0,0):T.one,(4,0):T.one,(8,0):l(r),(12,0):l(b),(3,1):l(h9),(7,1):l(h5),(11,1):T.one,(5,3):l(u),(9,3):l(v)}
C={(0,0):T.one}; P={(0,0):T.one}
def coeff(n,g):
 z=T.zero
 for (a,i),x in D.items():
  for (b,j),y in C.items():
   if i&j or ((i|j)&g)!=(i|j):continue
   zz=P.get((n-a-b,g^(i|j)),T.zero)
   if zz:z+=x*y*zz
 return z
for s in range(1,13):
 for g in range(4):
  if (s+g)%4:continue
  if s in (8,10,11,12):
   if s==8:C[s,g]=t
   P[s,g]=-coeff(s,g)
  else:
   d0=D.get((s,g),T.zero);c0=C.get((s-4,g),T.zero)
   if s<=7:C[s,g]=(1 if (s,g)==(5,3) else 0)-coeff(s,g)-d0+2*q*c0
   P[s,g]=d0-2*q*c0
R={n:coeff(32-n,g) for n,g in [(17,1),(23,3),(19,3),(15,3)]}
U,V=R[23].get((1,0),K.zero),R[23].get((0,0),K.zero)
L=R[17].get((0,1),K.zero)
assert R[17].degree(1)==1 and R[23].degree(0)==1 and R[23].degree(1)==0
B=fmpq_mpoly_ctx.get(('b','r'))
cv=lambda p:B.from_dict({s:fmpq(int(v.numerator),int(v.denominator)) for s,v in p.items()})
W=cv(detW.numer)
def sat(x,W):
 if x:
  while (f:=x.gcd(W)).total_degree()>0:x=x//f
 return x
D0=sat(cv(C0.numer),W)
def project(name,forms,guard):
 forms=[sat(cv(z.numer),guard) for z in forms if z]
 whole=[D0,*forms]
 print(name,'b,r degrees',[x.degrees() for x in whole],flush=True)
 G=fmpq_poly()
 for f in forms:
  out=D0.resultant(f,'b')
  if not out:continue
  z=[0]*(int(out.degrees()[1])+1)
  for (i,j),v in out.to_dict().items():
   assert i==0;z[int(j)]=v
  G=G.gcd(fmpq_poly(z))
  print(name,'r partial degree',G.degree(),flush=True)
 print(name,'exact factor degrees',[(x.degree(),e) for x,e in G.factor()[1]],flush=True)
 dump(([x.to_dict() for x in whole],guard.to_dict(),[(list(map(str,x.coeffs())),e) for x,e in G.factor()[1]]),
      open(f'/tmp/mf25-supra-pone-finite-{name}.pkl','wb'))
project('rankdrop',[rank],W)
G=W*cv(rank.numer)
project('t-pivot',[L],G)
project('q-pivot',[U,V],G*cv(L.numer))
def ev(P,x,y):
 return sum(c*(x**i if i else K.one)*(y**j if j else K.one) for (i,j),c in P.items())
q0=-V/U
t0=-ev(R[17],q0,K.zero)/L
project('normal',[ev(R[n],q0,t0) for n in (19,15)],G*cv(L.numer)*cv(U.numer))
