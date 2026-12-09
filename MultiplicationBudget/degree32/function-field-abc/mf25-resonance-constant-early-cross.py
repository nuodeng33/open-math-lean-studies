"""Cross terms in the two high constraints when D7 is already order eta^3."""
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
K,A,U,a,l,i,h,k,J,u,g,w=ring('A,U,a,l,i,h,k,J,u,g,w',QQ)
Ds={(0,0):K.one,(12,0):K.one,(2,2):a,(6,2):l,(10,2):i,
    (3,3):h,(7,3):k,(11,3):J,(5,3):u}
targets={(2,2):A,(3,3):U}
C={(0,0):K.one};P={(0,0):K.one}
def coef(s,g):
 ans=K.zero
 for (a0,i0),d0 in Ds.items():
  for (b0,j0),c0 in C.items():
   h0=P.get((s-a0-b0,g-i0-j0),K.zero)
   if h0:ans+=d0*c0*h0
 return ans
n=(0,2,3,4,5,6)
for s in range(1,13):
 for k0 in n:
  if k0==0 and s%4 or k0 in (2,4,6) and s%2 or k0 in (3,5) and s%2==0:continue
  if s in (8,10,11,12):
   P[s,k0]=targets.get((s,k0),K.zero)-coef(s,k0)
  else:
   d=Ds.get((s,k0),K.zero)
   if s<=7:C[s,k0]=targets.get((s,k0),K.zero)-coef(s,k0)-d
   P[s,k0]=d
for n,j in ((17,5),(18,4),(23,5),(19,5),(15,5)):
 f=coef(32-n,j)
 print(n,j,f,flush=True)
 if n in (17,18):assert not f
