"""Compute original high rows with the genuine critical F response."""
from pathlib import Path
from pickle import load,dump
from sympy.polys.rings import ring
p=Path(__file__).with_name('mf25-q-pole-low-projection.py')
s=p.read_text()
exec(s[:s.index('from sympy import groebner')])
RB,RF=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
def rec(uv):
 u,v=uv
 return K(K.ring.from_dict(u))/K(K.ring.from_dict(v))
T,q,t,F=ring('q,t,F',K)
v=[T.ground_new(rec(a))+F*T.ground_new(rec(b)) for a,b in RB]
a,l,i,u,v0=v
D={(0,0):1,(4,0):1,(8,0):r,(12,0):b,(3,1):h9,(7,1):h5,(11,1):1,
   (2,2):a,(6,2):l,(10,2):i,(5,3):u,(9,3):v0}
D={k:T(x) for k,x in D.items()}
C={(0,0):T.one};P={(0,0):T.one}
def coeff(s,g):
 out=T.zero
 for (a,i),d in D.items():
  for (b,j),c in C.items():
   if i&j or ((i|j)&g)!=(i|j):continue
   w=P.get((s-a-b,g^(i|j)),T.zero)
   if w:out+=d*c*w
 return out
for s in range(1,13):
 for g in range(4):
  if (s+g)%4:continue
  if s in (8,10,11,12):
   if s==8:C[s,g]=t
   P[s,g]=-coeff(s,g)
  else:
   d0=D.get((s,g),T.zero); c0=C.get((s-4,g),T.zero)
   if s<=7:C[s,g]=(1 if (s,g)==(5,3) else 0)-coeff(s,g)-d0+2*q*c0
   P[s,g]=d0-2*q*c0
def save(e):
 return {k:(dict(v.numer),dict(v.denom)) for k,v in e.items()}
R={n:coeff(32-n,g) for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]}
assert all(r.degree(1)<=1 and r.degree(2)<=1 for r in R.values())
for n,w in R.items():
 print(n,'q,t,F degree',tuple(w.degree(j) for j in range(3)),flush=True)
dump({n:save(w) for n,w in R.items()},open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','wb'))
pivot=R[17].diff(t)
assert pivot and pivot.degree(2)==0 and pivot.degree(0)==0
# The remaining resultant construction can clear the same unit t pivot
# by using each exact t slope and intercept, without algebraic substitution.
print('critical high17 normal t pivot',flush=True)
