"""Test exact absorption of the entire omega drift on the cancellation curve."""
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ,factor
K,r,w=field('r,w',QQ)
b=(3*r*r-4*r+1)/(2*r-3)
R,x=ring('x',K)
C=R.ground_new
d=x**12+x**8+C(r)*x**4+C(b)
Q,F=(x**32).div(d)
def co(p,n):return p.get((n,),K.zero)
L=lambda k:(-x**k*Q).rem(d)
A0=(x**29).rem(d)
a0,a1=co(L(9),9),co(L(5),9)
b0,b1=co(L(9),5)+2*co(F,8),co(L(5),5)
u0=-co(L(1),9)-w*co(A0,9)
u1=-co(L(1),5)+w*(co(F,8)-co(A0,5))
W=a0*b1-a1*b0
h=(u0*b1-u1*a1)/W
k=(a0*u1-b0*u0)/W
H=C(h)*x**9+C(k)*x**5+x
Q1,R1=(C(w)*x**29-H*Q).div(d)
def lower(E=R.zero,U=R.zero,F0=K.zero):
 Q2,R2=(-E*Q).div(d)
 R3=(C(F0)*x**27-H*Q2-E*Q1-U*Q).rem(d)
 c6=-2*co(E,10);c3=F0-2*co(U,7)+(6*h-2*w)*co(E,10)
 return [co(R2,6)-c6*co(F,8),co(R2,10),co(R3,11),co(R3,7),co(R3,3)-c3*co(F,8)]
cols=[lower(E=x**10),lower(E=x**6),lower(E=x**2),lower(U=x**7),lower(U=x**3)]
rhs=lower(F0=K.one)
A=[[cols[j][i] for j in range(5)]+[-rhs[i]] for i in range(5)]
for k0 in range(5):
 j=next(j for j in range(k0,5) if A[j][k0]);A[k0],A[j]=A[j],A[k0]
 ds=A[k0][k0];A[k0]=[v/ds for v in A[k0]]
 for j in range(5):
  if j!=k0 and (c:=A[j][k0]):A[j]=[u-c*v for u,v in zip(A[j],A[k0])]
a,l,i,u,v=[row[-1] for row in A]
print('exact low solution R10=0; l=',factor(l.as_expr()),flush=True)
print('whole exact omega family',[(str(factor(v0.numer.as_expr())),str(factor(v0.denom.as_expr()))) for v0 in (a,l,i,u,v)],flush=True)
D={(0,0):K.one,(4,0):K.one,(8,0):r,(12,0):b,(3,1):h,(7,1):k,(11,1):K.one,
   (2,2):a,(6,2):l,(10,2):i,(5,3):u,(9,3):v}
C0={(0,0):K.one};P={(0,0):K.one}
def cf(s,g):
 z=K.zero
 for (a,i),x in D.items():
  for (b,j),y in C0.items():
   if i&j or ((i|j)&g)!=(i|j):continue
   zz=P.get((s-a-b,g^(i|j)),K.zero)
   if zz:z+=x*y*zz
 return z
for s in range(1,13):
 for g in range(4):
  if (s+g)%4:continue
  if s in (8,10,11,12):
   if s==8:C0[s,g]=K.zero
   P[s,g]=-cf(s,g)
  else:
   d0=D.get((s,g),K.zero)
   if s<=7:C0[s,g]=(w if (s,g)==(3,1) else K.one if (s,g)==(5,3) else K.zero)-cf(s,g)-d0
   P[s,g]=d0
for n,g in [(17,1),(18,2),(19,3),(23,3),(15,3)]:
 z=cf(32-n,g)
 print(n,'identically zero' if not z else 'first omega order '+str(min(j for i,j in z.numer)),flush=True)
 if z:print(factor(z.as_expr()),flush=True)
