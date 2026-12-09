"""Unshifted beta=3alpha rows through eta^5, bounded q,t and rank-two class-three."""
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
from pickle import dump
K,q,t,p,r,b,h,k,a,l,i,u,v,A,U,F,nu,J0=ring('q,t,p,r,b,h,k,a,l,i,u,v,A,U,F,nu,J0',QQ)
D={(0,0):K.one,(4,0):p,(8,0):r,(12,0):b,(3,3):h,(7,3):k,(11,3):J0,
   (2,2):a,(6,2):l,(10,2):i,(5,5):u,(9,5):v}
# Frozen Y28 and pure even quadratic corrections have weight 4, class 0;
# no positive weight 1 exists, so they cannot change any retained row.
targets={(2,2):A,(3,3):U,(5,5):F}
n=(0,2,3,5)
C={(0,0):K.one};P={(0,0):K.one}
def coef(s,g):
 ans=K.zero
 for (a0,i0),d0 in D.items():
  for (b0,j0),c0 in C.items():
   w=P.get((s-a0-b0,g-i0-j0),K.zero)
   if w:ans+=d0*c0*w
 return ans
for s in range(1,13):
 for g in n:
  if (s-g)%4:continue
  if s in (8,10,11,12):
   if s==8:C[s,g]=t
   P[s,g]=targets.get((s,g),K.zero)-coef(s,g)
  else:
   d0=D.get((s,g),K.zero);c0=C.get((s-4,g),K.zero)
   if s<=7:C[s,g]=targets.get((s,g),K.zero)-coef(s,g)-d0+2*q*c0
   P[s,g]=d0-2*q*c0
assert C[2,2]==A-2*a and C[3,3]==U-2*h
print('C3 weight5 exact',C[5,5],flush=True)
print('t degrees:',[(z,coef(32-z,j).degree(t)) for z,j in [(23,5),(19,5),(18,2),(17,3),(15,5)]],flush=True)
R={z:coef(32-z,j) for z,j in [(23,5),(19,5),(18,2),(17,3),(15,5)]}
X,x=ring('x',K)
d=x**12+p*x**8+r*x**4+b
Q,R0=(x**32).div(d)
H=h*x**9+k*x**5+J0*x; E=a*x**10+l*x**6+i*x**2; T=u*x**7+v*x**3
Q1,R1=(U*x**29-H*Q).div(d);Q2,R2=(A*x**30-E*Q).div(d)
RR=(F*x**27-H*Q2-E*Q1-T*Q).rem(d)
def c(f,n):return f.get((n,),K.zero)
Lo={6:c(R2,6)-C[2,2]*c(R0,8),9:c(R1,9)-nu*c(R2,10),5:c(R1,5)-C[3,3]*c(R0,8),
    11:c(RR,11),7:c(RR,7),3:c(RR,3)-C[5,5]*c(R0,8),
    'prefix':3*u-F+6*a*h-3*h*A-3*a*U+2*A*U}
print('low support sizes',[(k0,len(z)) for k0,z in Lo.items()], 'high',[(n0,len(z)) for n0,z in R.items()],flush=True)
dump((tuple(map(str,K.gens)),{k0:dict(z) for k0,z in Lo.items()},{n0:dict(z) for n0,z in R.items()},dict(c(R2,10))),open('/tmp/mf25-resonance-original-leading-rows.pkl','wb'))
