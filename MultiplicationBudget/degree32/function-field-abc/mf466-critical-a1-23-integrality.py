#!/usr/bin/env python3
from fractions import Fraction as Q
from functools import reduce
from math import comb,gcd
from pathlib import Path
from sympy import Poly,symbols,QQ
from sympy.polys.rings import ring
from sympy.polys.domains import GF
import json,sys
p=23
raw=json.loads(Path(sys.argv[1]).read_text())
data=json.loads(Path(sys.argv[2]).read_text())
assert len(raw)==6 and len(data)==5
raw=[[(i,j,k,int(c)) for i,j,k,c in z]for z in raw]
data=[[(i,j,int(c)) for i,j,c in z]for z in data]
x=symbols('x')
def test(bb,rr):
 q0=[]
 bp=[bb**j for j in range(120)];rp=[rr**j for j in range(244)]
 for row in raw:
  a=[0]*(1+max(k for i,j,k,c in row))
  for i,j,k,c in row:a[k]+=c*bp[i]*rp[j]
  if not a[-1]:return False
  q0.append(Poly.from_list(a[::-1],x,domain=QQ))
 for j,g in enumerate(q0[1:]):
  assert q0[0].resultant(g)==sum(c*bp[i]*rp[k] for i,k,c in data[j])
 return True
assert sum(test(a,b) for a,b in [(0,0),(1,1),(2,-1),(-3,5),(7,4)])>=3
print('466 independent exact Sylvester comparisons at integer sections',flush=True)
S=[]
for j,row in enumerate(data):
 g=reduce(gcd,(c for i,k,c in row))
 assert g>0 and len(set((i,k) for i,k,c in row))==len(row)
 P={(i,k):c//g for i,k,c in row}
 assert max(i+k for i,k in P)==[174,182,175,183,242][j]
 S.append(P)
def hull(v):
 s=sorted(set(v))
 def cr(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
 def hh(seq):
  na=[]
  for z in seq:
   while len(na)>1 and cr(na[-2],na[-1],z)<=0:na.pop()
   na.append(z)
  return na
 return tuple(hh(s)[:-1]+hh(s[::-1])[:-1])
def norm(H):
 ans=[]
 for (a,b),(c,d) in zip(H,H[1:]+H[:1]):
  A,B=d-b,a-c;k=gcd(A,B)
  ans.append((A//k,B//k))
 return set(ans)
N=[]
for P in S:
 H=hull(P)
 assert H==hull(e for e,c in P.items() if c%p)
 N.append(norm(H))
rays=sorted((A,B)for A,B in set.intersection(*N) if max(A,B)>0)
assert rays==[(1,0),(1,1),(2,1),(3,2),(5,2)]
assert {max(i for i,j in S[0] if j==0),max(j for i,j in S[0] if i==0)}=={82,174}
assert S[0][82,0]%p and S[0][0,174]%p
U,z=ring('z',GF(p))
du=[]
for A,B in rays:
 H=U.zero
 for Z in S:
  W=max(i*A+j*B for i,j in Z)
  F=sum((v*z**(i if B else j) for (i,j),v in Z.items() if i*A+j*B==W),U.zero)
  assert F
  F=F.exquo(z**min(e[0] for e in F))
  H=H.gcd(F)
 H=H.monic()
 du.append((A,B,int(H.degree())))
 if (A,B)==(1,0):assert H==(z+1)**3
 elif (A,B)==(1,1):assert H==z-9
 else:assert H==1
print('466 exact support and pole-ray residue degrees',du,flush=True)
def transform(P,kind):
 if kind==0:
  d=max(i for i,j in P)
  return {(j,d-i):c for (i,j),c in P.items()}
 d=max(i+j for i,j in P)
 return {(i,d-i-j):c for (i,j),c in P.items()}
def jet(P,c,N):
 out={}
 for (j,k),a in P.items():
  if k>N:continue
  for i in range(min(j,N-k)+1):out[i,k]=out.get((i,k),0)+a*comb(j,i)*c**(j-i)
 return {e:a for e,a in out.items()if a}
def md(a):
 a=Q(a);return a.numerator*pow(a.denominator,-1,p)%p
ts=[jet(transform(Z,0),-1,3) for Z in S[:2]]
assert all(t and min(sum(ij)for ij in t)==3 for t in ts)
A,B=[sum((md(v)*z**i for (i,j),v in T.items() if i+j==3),U.zero)for T in ts]
assert A==18+4*z+4*z**3 and B==20+2*z+6*z**2
assert A.gcd(B)==1 and A.degree()==3
print('466 b-pole cubic tangent forms coprime, including infinity',flush=True)
c=Q(177,104)
assert md(c)==9
ts=[jet(transform(Z,1),c,1) for Z in S[:2]]
assert all(t and min(sum(ij)for ij in t)==1 for t in ts)
A,B=[[md(T.get((i,j),0))for i,j in [(0,1),(1,0)]]for T in ts]
assert [A,B]==[[18,9],[4,21]]
assert (A[0]*B[1]-A[1]*B[0])%p==20
print('466 diagonal pole linear tangent forms independent in the exact translated chart',flush=True)
print('466 MF25_CRITICAL_A1_CENTERS_23_INTEGRAL')
