"""Exact high equations at the remaining odd inactive residue."""
from flint import fmpq_poly,ctx
from pickle import load
ctx.threads=1
fs=load(open('/tmp/mf25-Wzero-inactive-low-fibers.pkl','rb'))
rr,odd,j,A=next(v for v in fs if len(v[0])==20)
assert j==list(range(5))
z=fmpq_poly([0,1]);f=fmpq_poly(rr);one=fmpq_poly([1]);zero=fmpq_poly()
def inv(x):
 a,b,_=x.xgcd(f);assert a.degree()==0
 return (b/a[0])%f
r=((1-z*z)/3)%f;b=(fmpq_poly([-2,4,-26,10,-11,1])*inv(18*fmpq_poly([4,-1,1])))%f
X=dict(zip(('a','l','i','u','v'),[-fmpq_poly(a[5]) for a in A[:5]]))
X.update(b=b,r=r,h=fmpq_poly(odd[0]),k=fmpq_poly(odd[1]),F=one)
names,_,H,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
def ev(D):
 out={}
 for I,a in D.items():
  e=dict(zip(names,I))
  if any(e[j] for j in ('A','U','J0')):continue
  x=fmpq_poly([a])
  for k,y in X.items():
   for _ in range(e[k]):x=x*y%f
  t=(e['q'],e['t'])
  out[t]=(out.get(t,zero)+x)%f
 return {k:x for k,x in out.items() if x}
Y={n:ev(X0) for n,X0 in H.items()}
print('exact high monomial supports',[(n,sorted(x)) for n,x in Y.items()],flush=True)
def trim(P):
 while P and not P[-1]:P.pop()
 return P
def rem(A,B):
 u=inv(B[-1]);A=A[:]
 while len(A)>=len(B):
  j=len(A)-len(B);q=A[-1]*u%f
  for i,x in enumerate(B):A[i+j]=(A[i+j]-q*x)%f
  trim(A)
 return A
def gcd(A,B):
 while B:A,B=B,rem(A,B)
 return A
def coef(D,t):
 return trim([D.get((j,t),zero) for j in range(max((i for i,k in D if k==t),default=-1)+1)])
def mul(A,B):
 R=[zero]*(max(0,len(A)+len(B)-1))
 for i,a in enumerate(A):
  for j,b in enumerate(B):R[i+j]=(R[i+j]+a*b)%f
 return trim(R)
def sub(A,B):return trim([((A[i] if i<len(A) else zero)-(B[i] if i<len(B) else zero))%f for i in range(max(len(A),len(B)))])
P=gcd(coef(Y[23],0),coef(Y[19],0))
print('q gcd first two exact degree',len(P)-1,flush=True)
for i,j in [(17,18),(17,15),(18,15)]:
 K=sub(mul(coef(Y[i],1),coef(Y[j],0)),mul(coef(Y[i],0),coef(Y[j],1)))
 P=gcd(P,K)
 print('q gcd with affine t compatibility',i,j,len(P)-1,flush=True)
assert len(P)==1
