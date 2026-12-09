"""Bounded first odd equations allowing D7,D3 already of order eta^3."""
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
K,q,t,p,r,b,h,k,J0,s,z,U,G=ring('q,t,p,r,b,h,k,J0,s,z,U,G',QQ)
D={(0,0):K.one,(4,0):p,(8,0):r,(12,0):b,(3,1):h,(7,1):k,(11,1):J0,(5,1):s,(9,1):z}
targets={(3,1):U}
C={(0,0):K.one};P={(0,0):K.one}
def get(s,g):
 out=K.zero
 for (a,i),d in D.items():
  for (b,j),c in C.items():
   w=P.get((s-a-b,g-i-j),K.zero)
   if w:out+=d*c*w
 return out
for L in range(1,13):
 for g in (0,1):
  if g==0 and L%4 or g==1 and L%2==0:continue
  if L in (8,10,11,12):
   if L==8:C[L,g]=t
   P[L,g]=targets.get((L,g),K.zero)-get(L,g)
  else:
   dd=D.get((L,g),K.zero);cc=C.get((L-4,g),K.zero)
   if L<=7:C[L,g]=targets.get((L,g),K.zero)-get(L,g)-dd+2*q*cc
   P[L,g]=dd-2*q*cc
X,x=ring('x',K)
d=x**12+p*x**8+r*x**4+b
Q,R=(x**32).div(d)
O=h*x**9+s*x**7+k*x**5+z*x**3+J0*x
R1=(U*x**29-O*Q).rem(d)
def coef(P,n):return P.get((n,),K.zero)
V=[coef(R1,n)-(G if n==9 else K.zero)-(C.get((8-n,1),K.zero)*coef(R,8) if n in (5,3) else K.zero) for n in (11,9,7,5,3)]
H=[get(32-n,1) for n in (23,19,17,15)]
print('p=r=0 low',[(n,f.evaluate([(p,0),(r,0)])) for n,f in zip((11,9,7,5,3),V)],flush=True)
print('p=r=0 high',[(n,f.evaluate([(p,0),(r,0)])) for n,f in zip((23,19,17,15),H)],flush=True)
from pickle import dump
dump((tuple(map(str,K.gens)),[dict(x) for x in V],[dict(x) for x in H]),open('/tmp/mf25-resonance-first-rank-degenerate-high.pkl','wb'))
