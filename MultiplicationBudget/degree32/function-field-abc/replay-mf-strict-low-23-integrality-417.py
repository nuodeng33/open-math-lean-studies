import re,json
from math import gcd
from functools import reduce
from sympy import Poly,symbols
from pathlib import Path
from fractions import Fraction as F
from math import comb
from hashlib import sha256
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
def hull(v):
 s=sorted(v)
 def cross(o,A,B):return (A[0]-o[0])*(B[1]-o[1])-(A[1]-o[1])*(B[0]-o[0])
 def half(z):
  out=[]
  for n in z:
   while len(out)>1 and cross(out[-2],out[-1],n)<=0:out.pop()
   out.append(n)
  return out
 return half(s)[:-1]+half(s[::-1])[:-1]
def normals(H):
 ans=[]
 for (a,b),(c,d) in zip(H,H[1:]+H[:1]):
  A,B=d-b,a-c;g=gcd(A,B)
  if max(A,B)>0:ans.append((A//g,B//g))
 return set(ans)
def poly_face(v,A,B,p=None):
 w=max(i*A+j*B for i,j in v)
 T={ (i,j):c for (i,j),c in v.items() if i*A+j*B==w}
 m=min(i for i,j in T);M=max(i for i,j in T)
 if M==m:
  m=min(j for i,j in T)
  cf={j-m:c for (i,j),c in T.items()}
 else:cf={i-m:c for (i,j),c in T.items()}
 return Poly.from_dict({(i,):c for i,c in cf.items()},x,modulus=p)
data=(Path(__file__).resolve().parent/'strict-low-regular-numerators-408.json').read_bytes()
assert sha256(data).hexdigest()=='2fabafd438c6d6487888f61feea411dcd6f845b42d2d681a119001ec178afc8f'
S=list(map(parse,json.loads(data)))[:3]
p=23
H=hull(S[0])
assert all(S[0][v]%p for v in H)
assert max((i,c%p) for (i,j),c in S[0].items() if j==0)==(28,6)
assert max((j,c%p) for (i,j),c in S[0].items() if i==0)==(56,4)
rays=normals(H)
assert rays=={(1,0),(1,1),(2,1),(3,2)}
def closed_face(G,a,b):
 w=max(i*a+j*b for i,j in G)
 face={e:c for e,c in G.items() if e[0]*a+e[1]*b==w}
 assert any(c%p for c in face.values())
 return poly_face(G,a,b,p)
for a,b in ((2,1),(3,2)):
 pp=[closed_face(G,a,b) for G in S]
 assert reduce(lambda u,v:u.gcd(v),pp).degree()==0
print('417 H19 integral vertices; four candidate pole slopes; (2,1),(3,2) excluded')

def md(v):
 v=F(v)
 return v.numerator*pow(v.denominator,-1,p)%p
c=F(1905,1184)
face=[closed_face(G,1,1) for G in S]
G=reduce(lambda u,v:u.gcd(v),face).monic()
assert G==Poly(x-md(c),x,modulus=p)
def jets(G,M,c,N,swap=False):
 d={}
 for (i,j),v in G.items():
  if swap:i,j=j,i
  k=M-i if swap else M-i-j
  if k>N:continue
  for x0 in range(0,min(i,N-k)+1):
   key=x0,k
   d[key]=d.get(key,0)+v*comb(i,x0)*c**(i-x0)
 return {e:v for e,v in d.items() if v}
def at(T,u):
 return (T.get((0,0),0),
         T.get((0,1),0)+T.get((1,0),0)*u,
         T.get((0,2),0)+T.get((1,1),0)*u+T.get((2,0),0)*u*u)
T=[jets(G,max(i+j for i,j in G),c,2) for G in S]
assert all((0,0) not in G for G in T)
A=T[0][(1,0)]
assert md(A)!=0
u=-T[0][(0,1)]/A
dH=at(T[1],u)
assert (T[1].get((1,0),0),T[1].get((0,1),0))==(0,0)
assert dH[:2]==(0,0) and md(dH[2])==2
print('417 diagonal pole excluded by exact constant/linear vanishing and a unit quadratic jet')
G=closed_face(S[0],1,0)
fac=G.factor_list()[1]
assert sorted((g.degree(),a) for g,a in fac)==[(1,2)]+[(2,1)]*6
assert G.eval(-1)==0
Q=[]
for k in (0,2):
 G=S[k]
 # z^M G(b,r) with b=1/z and r=-1+X.
 D={}
 M=max(i for i,j in G)
 for (i,j),v in G.items():
  iz=M-i
  if iz>2:continue
  for ix in range(min(j,2-iz)+1):
   D[ix,iz]=D.get((ix,iz),0)+v*comb(j,ix)*(-1)**(j-ix)
 assert all(v==0 for (i,j),v in D.items() if i+j<2)
 Q.append(Poly(sum(v*x**i for (i,j),v in D.items() if i+j==2),
               x,modulus=p))
assert Q==[Poly(6*x**2+2*x+15,x,modulus=p),Poly(7*x**2+8*x+20,x,modulus=p)]
assert Q[0].gcd(Q[1]).degree()==0
print('417 isolated b-pole: six even residue factors and one excluded rational double packet')
print('417 MF25_ODD_LOCAL_23_CENTERS_INTEGRAL')
