from pathlib import Path
import sys
from sympy import Poly,symbols
P=23
b=symbols('b')
v=iter(map(int,Path(sys.argv[1]).read_text().split()))
count=next(v); data=[]
for k in range(count):
 n,db,dr=[next(v)for _ in range(3)]
 data.append((db,dr,[(next(v),next(v),next(v)) for j in range(n)]))
out=[list(map(int,s.split()))for s in Path(sys.argv[2]).read_text().splitlines()]
assert len(out)==2 and all(out)
def fixed(f,g,m,n):
 if f.is_zero or g.is_zero:return 0
 a=m-f.degree();e=n-g.degree()
 if a and e:return 0
 z=int(f.resultant(g))
 if a:return z*pow(int(g.LC()),a,P)*(-1)**(a*n)%P
 return z*pow(int(f.LC()),e,P)%P
def ev(v,t):
 ans=0
 for x in v[::-1]:ans=(ans*t+x)%P
 return ans
for a in range(P):
 ps=[]
 for d,B,F in data:
  L=[0]*(d+1)
  for i,j,c in F:L[i]=(L[i]+c*pow(a,j,P))%P
  ps.append(Poly(L[::-1],b,modulus=P))
 for j,g in enumerate(ps[1:]):
  assert fixed(ps[0],g,data[0][0],data[j+1][0])==ev(out[j],a)
print('470 independent scalar fixed-degree resultants agree on all 23 sections')
print('470 projection degrees',[len(z)-1 for z in out])
