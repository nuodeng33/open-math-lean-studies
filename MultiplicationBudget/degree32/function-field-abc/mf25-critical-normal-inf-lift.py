"""Exact local lower bounds on the two ordinary critical b-resultants."""
from flint import ctx,fmpz_mod_poly_ctx,fmpq_poly,fmpq_mpoly_ctx,fmpq,fq_default_ctx,fq_default_poly_ctx
from fractions import Fraction
from pickle import load
from math import isqrt
ctx.threads=1
F,S,G=load(open('/tmp/mf25-critical-prefix-factor-first.pkl','rb'))
assert len(F)==1 and F[0][1]==1
P=F[0][0]; rows=[P,S[18],S[15]]
def coeffs(d):
 z={}
 for (i,j),a in d.items():z.setdefault(i,{})[j]=a
 return [fmpq_poly([z.get(i,{}).get(j,0) for j in range(max(z.get(i,{}),default=0)+1)]) for i in range(max(z,default=0)+1)]
R=list(map(coeffs,rows))
def qq(a,p):
 a=int(a);B=isqrt(p//2);x,y=p,a;u,v=0,1
 while y>B:
  n=x//y;x,y=y,x-n*y;u,v=v,u-n*v
 assert v and abs(v)<=B
 return fmpq(y,v)
def residue_b(f):
 p=65537;U=fmpz_mod_poly_ctx(p)
 def mp(v):return U([int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in v])
 m=mp(f).monic(); ans=U([])
 for h,e in m.factor()[1]:
  assert e==1
  E=fq_default_ctx(modulus=h,fq_type='FQ_NMOD')
  B=fq_default_poly_ctx(E)
  z=B([E([int(y) for y in mp(x)%h]) for x in R[0]])
  k=[g for g,e in z.factor()[1] if g.degree()==1 and e>=8];assert len(k)==1
  v=U([int(x) for x in (-k[0][0]).polynomial()])
  co=m//h;ans+=co*((co.inverse_mod(h)*v)%h)
 return fmpq_poly([qq(t,p) for t in ans])
def shift(A,b):
 C=[]
 for x in A[::-1]:
  C=[a*b+(C[i-1] if i else x) for i,a in enumerate(C)]+[C[-1]] if C else [x]
 return C
def ord_f(x,f):
 if not x:return 10000
 n=0
 while x:
  y,e=divmod(x,f)
  if e:break
  n+=1;x=y
 return n
def slopes(vals):
 L=[]
 for i,y in enumerate(vals):
  if y>=10000:continue
  while len(L)>1:
   (a,u),(b,v)=L[-2:]
   if (v-u)*(i-b)<(y-v)*(b-a):break
   L.pop()
  L.append((i,y))
 return [(0,10000,L[0][0])]+[(a,Fraction(v-w,b-a),b-a) for (a,v),(b,w) in zip(L,L[1:])]
def scale(A,e):
 m=max(e*i+2*a.degree() for i,a in enumerate(A) if a)
 t=fmpq_poly([0,1])
 B=[fmpq_poly([(a[(m-e*i-j)//2] if (m-e*i-j)%2==0 and (m-e*i-j)>=0 else 0) for j in range(20)]) for i,a in enumerate(A)]
 return m,B
for e in (5,):
 X=[scale(A,e) for A in R]
 V=[fmpq_poly([x[0] for x in zz]) for v,zz in X]
 for n,P in enumerate(V[1:]):
  h=V[0]
  while h[0]==0:h=h//fmpq_poly([0,1])
  J=h.gcd(P)
  while (a:=(h//J).gcd(J)).degree()>0:J*=a
  print('scale',e,n,'initial degrees',[v.degree() for v in V],'common cluster',J.factor(),flush=True)
exec(open('/tmp/mf25-critical-normal-Hlift-helpers.py').read())
t=fmpq_poly([0,1]);N=18
X=[scale(A,5)[1] for A in R]
A0=fmpq_poly([x[0] for x in X[0]])
H0=fmpq_poly([fmpq(1,12),0,1])
K,E=divmod(A0,H0);assert not E
g,u,v=K.xgcd(H0);assert g.degree()==0
J=(u/g[0])%H0
H=[fmpq_poly([x]) for x in H0]
for k in range(1,N):
 m=t**(k+1);U=rem([x%m for x in X[0]],H,m)
 sig=fmpq_poly([a[k] for a in U])
 V=(sig*J)%H0
 for j in range(2):H[j]+=t**k*V[j]
assert not any(rem([x%(t**N) for x in X[0]],H,t**N))
for i,P in enumerate(X[1:]):
 S=rem(P,H,t**N);T=mulx(S,H,t**N)
 value=det([S,T],t**N)
 print('exact infinity norm drop in t',i,min(N,ord_f(value,t)),flush=True)
