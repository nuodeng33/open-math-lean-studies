"""Check the occupancy derivative and centered contractions on every elementary four-form."""
from itertools import combinations
def sign(a,b):return (-1)**sum((b & ((1<<i)-1)).bit_count()for i in range(n)if a>>i&1)
def prod(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
    if not i&j: c[i|j]=c.get(i|j,0)+x*y*sign(i,j)
 return {k:t for k,t in c.items() if t}
def dot(a,b):return sum(x*b.get(k,0)for k,x in a.items())
def low(a,b):
 c={}
 for i,x in a.items():
  for j,y in b.items():
    if j&i==i: c[i^j]=c.get(i^j,0)+x*y*sign(i,i^j)
 return {k:t for k,t in c.items()if t}
def q(a):
 return {(1<<i)|(1<<(i+1)):v for i,v in enumerate(a)if i%2==0}
def skew(mask,c):
 return {(1<<i)|(1<<(i^mask)):(-1)**((i&c).bit_count()) for i in range(n)if i<i^mask}
def check(n0,P,D,s):
 # s indicates commute (+1) or anticommute (-1)
 N=n0//2
 m=dot(P,D)
 a=prod(P,P);b=prod(D,D)
 assert low(D,a)=={k:v for k in set(P)|set(D)if(v:=2*m*P.get(k,0)-2*s*D.get(k,0))}
 for I in combinations(range(n0),4):
    W={sum(1<<i for i in I):1}
    lhs=dot(P,low(D,low(D,prod(P,W))))-2*m*dot(P,low(D,W))-N*dot(b,W)
    rhs=-4*dot(b,W)-2*s*dot(a,W)
    assert lhs==rhs
for n in (4,8,12,16):
 D=skew(1,1)
 for p,s in ((D,1),(skew(1,3),1),(skew(2,3),-1)):
    check(n,p,D,s)
print('PASS: commutation, centered square, every four-letter mask for 4,8,12,16')
