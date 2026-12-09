"""Without inverting the five-row matrix, compatibility affine in F."""
from itertools import permutations,combinations
from pathlib import Path
from pickle import dump
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,ctx
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
Z0=(x**27).rem(d)
col=[K.zero,K.zero,coef(Z0,11),coef(Z0,7),coef(Z0,3)-C8]
for j,u in enumerate(col):m[j][6]=-u
def det(C):
 res=K.zero
 for p in permutations(range(5)):
  z=K.one
  for i,j in enumerate(p):z*=C[i][j]
  res+=(-1)**sum(p[i]>p[j] for i,j in combinations(range(5),2))*z
 return res
org=[r[:5] for r in m]
P=det(org)
A=fmpq_mpoly_ctx.get(('b','r'))
def cv(M):
 return A.from_dict({k+(0,)*(2-len(k)):fmpq(int(c.numerator),int(c.denominator)) for k,c in M.items()})
def sat(x,G):
 if not x:return x
 while (y:=x.gcd(G)).total_degree()>0:x=x//y
 return x
W=cv(detW.numer);P=sat(cv(P.numer),W)
Ns=[]
for i in range(5):
 res=[]
 for j in range(2):
  h=[r[:i]+[v[5+j]]+r[i+1:] for r,v in zip(org,m)]
  res.append(det(h))
 Ns.append(res)
print('exact low affine Cramer matrix generated, determinants noninverted',flush=True)
K0=[]
for (u,v),(x,y) in combinations(Ns,2):
 z=u*y-v*x
 if z:K0.append(sat(cv(z.numer),W))
if pzero:
 G=P
 for x in K0:G=G.gcd(x)
 print('p=0 rank-singular affine compatibility b support',G.factor(),flush=True)
 assert G.total_degree()==P.total_degree()
 print("affine forcing means the ordinary Cramer-pair screen alone excludes nothing",flush=True)
else:
 print('p=1 exact compatibility polynomial b,r degrees',[x.degrees() for x in K0],flush=True)
 dump((P.to_dict(),[x.to_dict() for x in K0]),open('/tmp/mf25-critical-singular-proj.pkl','wb'))
 H=fmpq_poly()
 for f in sorted(K0,key=lambda k:k.total_degree()):
  e=P.resultant(f,'b')
  if not e:continue
  z=[fmpq(0)]*(int(e.degrees()[1])+1)
  for (i,j),c in e.to_dict().items():
   assert i==0;z[int(j)]=c
  H=H.gcd(fmpq_poly(z))
  print('p=1 common r-degree',H.degree(),flush=True)
 if H: print('p=1 irreducible exact remaining degrees',[(x.degree(),e) for x,e in H.factor()[1]],flush=True)
 else: print('all pair constraints have the determinant as a common component',flush=True)
