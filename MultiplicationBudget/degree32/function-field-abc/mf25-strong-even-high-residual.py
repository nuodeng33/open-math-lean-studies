"""Ordinary B chart, dominant even perturbation; q,t independent and finite.
Formal bidegrees (1,0)=j, (0,1)=epsilon. j² is o(epsilon)."""
from pathlib import Path
from sympy.polys.rings import ring
from pickle import dump
from sys import argv
src=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(src[:src.index('from sympy import groebner')])
cross='--cross-p0' in argv
if cross:
 assert pzero
 from itertools import permutations
 from functools import reduce
 A=[m[i][:5] for i in (0,2,3,4)]
 def cof(j):
  ix=[i for i in range(5) if i!=j]
  d=K.zero
  for P in permutations(range(4)):
   h=K.one
   for k,l in enumerate(P):h*=A[k][ix[l]]
   d+=(-1)**(j+sum(P[k]>P[l] for k in range(4) for l in range(k+1,4)))*h
  return d
 vs=list(map(cof,range(5)))
 assert any(vs)
 assert all(not sum((c*v for c,v in zip(row,vs)),K.zero) for row in A)
 den=reduce(lambda a,b:a.lcm(b),(x.denom for x in vs))
 vs=[den.exquo(x.denom)*x.numer for x in vs]
 gcd=reduce(lambda a,b:a.gcd(b),vs)
 g=gcd
 while g.degree()>0:
  h=g.gcd(detW.numer)
  assert h.degree()>0,('unhandled homogeneous rank-drop support',g)
  g=g.exquo(h)
 for x in A:
  for y in x:
   d=y.denom
   while d.degree()>0:
    h=d.gcd(detW.numer)
    assert h.degree()>0
    d=d.exquo(h)
 a,l,i,u,v=(K(y.exquo(gcd)) for y in vs)
 print('low 4x5 cross product primitive, determinant P no longer needed',flush=True)
else:
 A=[row[:5]+[K(int(j==1))] for j,row in enumerate(m)]
 for k in range(5):
  L=next(i for i in range(k,5) if A[i][k]); A[k],A[L]=A[L],A[k]
  c=A[k][k]; A[k]=[x/c for x in A[k]]
  for j in range(5):
   if j!=k and (c:=A[j][k]):
    A[j]=[x-c*y for x,y in zip(A[j],A[k])]
 a,l,i,u,v=(row[-1] for row in A)
 print('low response B^-1 e2 ready',flush=True)
T,q,t=ring('q,t',K)
p=K(int(not pzero))
D={(0,0):1,(4,0):p,(8,0):r,(12,0):b,(3,1):h9,(7,1):h5,(11,1):1,
   (2,2):a,(6,2):l,(10,2):i,(5,3):u,(9,3):v}
D={k:T.ground_new(x) for k,x in D.items()}
C={(0,0):T.one}; P={(0,0):T.one}
def coeff(s,g):
    f=T.zero
    for (la,of),d in D.items():
      for (lb,oc),c in C.items():
        # The numerical grade is bit coding, not addition with carry.
        if of&oc or (of|oc)&g!=(of|oc):continue
        z=P.get((s-la-lb,g^(of|oc)),T.zero)
        if z: f+=d*c*z
    return f
for s in range(1,13):
  for g in range(4):
    if (s+g)%4:continue
    if s in (8,10,11,12):
      if s==8:C[s,g]=t
      P[s,g]=-coeff(s,g)
    else:
      d0=D.get((s,g),T.zero); c0=C.get((s-4,g),T.zero)
      if s<=7: C[s,g]=-coeff(s,g)-d0+2*q*c0
      P[s,g]=d0-2*q*c0
rows={}
for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]:
    z=coeff(32-n,g)
    rows[n]={k:(dict(v.numer),dict(v.denom)) for k,v in z.items()}
    print(n,'profile',sorted(z),[(k,len(v.numer),len(v.denom)) for k,v in z.items()],flush=True)
with open('/tmp/mf25-strong-even-rows-'+('p0-cross' if cross else 'p0' if pzero else 'p1')+'.pkl','wb') as f:dump(rows,f)
