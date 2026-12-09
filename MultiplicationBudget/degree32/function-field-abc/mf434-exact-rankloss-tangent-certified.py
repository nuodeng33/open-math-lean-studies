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
from pathlib import Path
from fractions import Fraction
from math import lcm
from sympy.polys.agca.extensions import MonogenicFiniteExtension
from sympy import Rational as Q, expand, sympify
import sys
S=list(map(parse,json.loads(Path(sys.argv[1]).read_bytes())))
data=json.loads(Path(sys.argv[2]).read_bytes())
P3=3*x**3-6*x*x+9*x-4
P6=12*x**6-48*x**5+95*x**4-104*x**3+78*x**2-36*x+7
B3=-x*x/2+2*x-Q(5,6)
B6=-Q(12,35)*x**5+Q(6,7)*x**4-Q(10,7)*x**3+Q(29,35)*x*x+Q(18,35)*x-Q(1,5)
def init(P0,B0):
 P=Poly(P0,x);a=int(P.LC());d=P.degree()
 C=[int(P.nth(j))*a**(d-1-j) for j in range(d)]
 E=[Fraction(v) for v in reversed(Poly(expand(B0.subs(x,x/a)),x).all_coeffs())]
 lam=lcm(a,*(x.denominator for x in E));assert lam%23
 Z=(0,)*d;O=(1,)+(0,)*(d-1)
 B=tuple(int(lam*e) for e in E)+(0,)*(d-len(E))
 def add(A,B):return tuple(x+y for x,y in zip(A,B))
 def mul(A,B):
  if not any(A) or not any(B):return Z
  out=[0]*(2*d-1)
  for i,x0 in enumerate(A):
   if x0:
    for j,y0 in enumerate(B):
     if y0:out[i+j]+=x0*y0
  for k in range(2*d-2,d-1,-1):
   y=out[k]
   if y:
    for i,x0 in enumerate(C):out[k-d+i]-=y*x0
  return tuple(out[:d])
 def rt(A):
  if not any(A):return Z
  v=A[-1];l=lam//a
  return tuple(l*((A[i-1] if i else 0)-v*C[i]) for i in range(d))
 def shift(F,M0,N):
  z=[Z]*(N+1);seen=0
  for A in F[::-1]:
   for j in range(min(seen,N),0,-1):z[j]=add(M0(z[j]),z[j-1])
   z[0]=add(M0(z[0]),A)
   seen+=1
  return z
 def jet(G,N):
  u=max(i for i,j in G);v=max(j for i,j in G);w=max(i+j for i,j in G)
  LP=[lam**i for i in range(w+1)]
  GE=[[Z]*(v+1) for i in range(u+1)]
  for (i,j),c in G.items():GE[i][j]=(c*LP[w-i-j],)+(0,)*(d-1)
  JS=[shift(g,rt,N) for g in GE]
  out={}
  for j in range(N+1):
   Q=shift([g[j] for g in JS],lambda z:mul(z,B),N-j)
   for i,z in enumerate(Q):
    if any(z):out[i,j]=z
  return out
 return a,lam,jet

def trim(a):
 while a and not a[-1]:a.pop()
 return a
def divmod0(a,b,K):
 q=[K.zero]*max(0,len(a)-len(b)+1);a=list(a);v=b[-1].inverse()
 while len(a)>=len(b):
  k=len(a)-len(b);c=a[-1]*v;q[k]=c
  for j,w in enumerate(b):a[j+k]-=c*w
  trim(a)
 return trim(q),a
def gcd0(a,b,K):
 while b:a,b=b,divmod0(a,b,K)[1]
 if a:
  c=a[-1].inverse()
  return [w*c for w in a]
 return []

a0,lam0,T0=init(P3,B3)
a1,lam1,T1=init(P6,B6)
Js=[]
for which,T in enumerate((T0,T1)):
 A=[]
 for j,N in enumerate((10,20,20,8)):
  G=T(S[j],N)
  assert G
  mn=min(i+j for i,j in G)
  assert mn==N
  print('434 exact order locus',which,'polynomial',j,'order',mn,flush=True)
  A.append((mn,{i:c for (i,j),c in G.items() if i+j==mn}))
 Js.append(A)
out={}
for ind,(d,lst,mult,bst) in enumerate(data,1):
 if ind not in (3,6,7):continue
 f=Poly.from_list(lst,x,modulus=23);K=MonogenicFiniteExtension(f)
 rr=K.generator
 which=0 if ind==6 else 1;tt=rr*(a0 if which==0 else a1)
 PM=Poly((P3,P6)[which],x,modulus=23)
 assert PM.gcd(PM.diff()).degree()==0 and PM.rem(f).is_zero
 def evR(B):
  q0=Poly(B,x,domain='QQ')
  return sum((K.convert(int(c.p)%23*pow(int(c.q),-1,23)%23)*rr**j
              for (j,),c in q0.terms()),K.zero)
 assert evR((B3,B6)[which])==K.convert(sympify(bst,locals={'x':x}))
 def ev(A):
  v=K.zero
  for z in A[::-1]:v=v*tt+K.convert(z%23)
  return v
 X=[]
 for N,D in Js[which]:
  X.append(trim([ev(D.get(j,())) for j in range(N+1)]))
 assert all(X)
 G=gcd0(gcd0(X[0],X[1],K),X[2],K)
 print('434 affine tangent gcd degree packet',ind,len(G)-1,
       'and infinity',all(len(A)<N+1 for A,(N,D) in zip(X[:3],Js[which][:3])),
       'with guard gcd',len(gcd0(G,X[3],K))-1,flush=True)
 print('434 gcd coefficients', [str(v.as_expr()) for v in G],flush=True)
 assert not all(len(A)<N+1 for A,(N,D) in zip(X[:3],Js[which][:3]))
 assert len(gcd0(G,X[3],K))==len(G)
 if ind==6:
  assert len(G)==2;roots=[-G[0]]
 else:
  assert len(G)==4
  d0=gcd0(G,[j*G[j] for j in range(1,len(G))],K)
  assert len(d0)==2
  A=-d0[0];B=-(G[2]+2*A)
  assert A!=B and G==[-A*A*B,A*A+2*A*B,-2*A-B,K.one]
  roots=[A,B]
 out[ind]=[str(z.as_expr()) for z in roots]
 assert len(roots) in (1,2)
assert set(out)=={3,6,7}
if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps(out,indent=2)+'\n')
print('434 five exact tangent directions exhaust three residual packets')
