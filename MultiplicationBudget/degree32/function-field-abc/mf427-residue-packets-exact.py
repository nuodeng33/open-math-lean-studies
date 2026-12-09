import re,json
from math import gcd
from functools import reduce
from sympy import Poly,symbols
x=symbols('x')
def parse(z):
 v={}
 for t in z.replace(' - ',' + -').split(' + '):
  const=t
  ex=[]
  for s in ('b','r'):
   m=re.search(rf'{s}(?:\*\*(\d+))?',const)
   ex.append(int(m[1] or 1) if m else 0)
   if m:
    a,b=m.span()
    const=const[:a]+const[b:]
  cc=const.replace('*','').replace(' ','')
  assert '/' not in cc
  v[tuple(ex)]=int((cc if cc not in ('','-') else cc+'1'))
 h=reduce(gcd,v.values())
 return {e:c//h for e,c in v.items()}
from pathlib import Path
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy import GF
from hashlib import sha256
import sys
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='2fabafd438c6d6487888f61feea411dcd6f845b42d2d681a119001ec178afc8f'
S=list(map(parse,json.loads(raw)))
axis=Path(sys.argv[2])
P=Poly(list(reversed(list(map(int,axis.read_text().split())))),x,modulus=23)
assert P.degree()==252
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def divmod0(a,b,K):
 q=[K.zero]*max(0,len(a)-len(b)+1);a=list(a)
 inv=b[-1].inverse()
 while len(a)>=len(b):
  k=len(a)-len(b);v=a[-1]*inv;q[k]=v
  for j,t in enumerate(b):a[j+k]-=v*t
  trim(a)
 return trim(q),a
def gcd0(a,b,K):
 while b:a,b=b,divmod0(a,b,K)[1]
 if a:
  c=a[-1].inverse()
  return [w*c for w in a]
 return []
fibers=[]; data=[]
for f,k in P.factor_list()[1]:
 if f.degree()%2==0:continue
 K=MonogenicFiniteExtension(f.monic());t=K.generator
 Pows=[K.one]
 for i in range(112):Pows.append(Pows[-1]*t)
 def ev(G):
  tab=[K.zero]*(max(i for i,j in G)+1)
  for (i,j),c in G.items():
   if c%23:tab[i]+=K.convert(c%23)*Pows[j]
  return trim(tab)
 A,B,C,D=map(ev,S)
 G=gcd0(gcd0(A,B,K),C,K)
 gg=G
 if G:
  while len(gg)>1:
   d=gcd0(gg,D,K)
   if len(d)==1:break
   gg,rem=divmod0(gg,d,K);assert not rem
 else:print('all rows identically zero at degree',f.degree(),flush=True)
 assert G and len(gg)==1
 d=len(G)-1
 assert 0<d<23
 b0=-G[-2]*K.convert(d).inverse()
 from math import comb
 assert G==[K.convert(comb(d,j))*(-b0)**(d-j) for j in range(d+1)]
 fibers.append((f.degree(),d))
 data.append([f.degree(),[int(t)%23 for t in f.all_coeffs()],d,str(b0.as_expr())])
 print('427 sole b residue of multiplicity',d,'over r degree',f.degree(),flush=True)
 print('r',f.degree(),str(f.as_expr()) if f.degree()<=7 else 'large factor',
       'all',len(G)-1,'unguarded',len(gg)-1,'guard degree',len(D)-1,flush=True)
assert sorted(f for f,d in fibers)==[1,1,1,1,1,3,5,5,7,15,19,57]
assert sum(d==10 for f,d in fibers)==3
assert sum(d==2 for f,d in fibers)==3
print('427 exactly twelve odd closed residue packets; all are guard-zero')
if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps(data,indent=2)+'\n')
# Exclude the exact affine packet (b,r)=(0,1) by a unit cubic jet.
from fractions import Fraction as Fr
from math import comb
def taylor(G):
 ts={}
 for (i,j),c in G.items():
  if i>3:continue
  for a in range(min(j,3-i)+1):ts[a,i]=ts.get((a,i),0)+c*comb(j,a)
 return ts
def mul(A,B,n):
 out=[0]*(n+1)
 for i,a in enumerate(A[:n+1]):
  for j,b in enumerate(B[:n+1-i]):out[i+j]+=a*b
 return out
def eval_jet(T,g,n):
 pp=[[1]+[0]*n]
 for i in range(n):pp.append(mul(pp[-1],g,n))
 out=[0]*(n+1)
 for (i,j),c in T.items():
  if i+j<=n:
   for h in range(n+1-j):out[j+h]+=pp[i][h]*c
 return out
A,B,C,D=map(taylor,S)
assert all(Q[0,0]==0 for Q in [A,B,C,D])
u=A[1,0];assert u%23
g=[0]*4
for j in range(1,4):g[j]=-Fr(eval_jet(A,g,j)[j],u)
assert not any(eval_jet(A,g,3))
L=eval_jet(B,g,3)
assert L[:3]==[0,0,0] and L[3].numerator*pow(L[3].denominator,-1,23)%23==7
print('427 affine disk (0,1) has only the exact guard-forbidden center')
print('427 MF25_ODD_RESIDUES_GUARD_ZERO_23')
