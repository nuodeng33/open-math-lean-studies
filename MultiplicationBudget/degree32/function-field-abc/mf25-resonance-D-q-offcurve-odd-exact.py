from flint import fmpz,fmpq,fmpq_poly,fmpq_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
from pickle import load,dump
from math import isqrt
ctx.threads=1
_,da,db,qa,qb,G0,H0,C0=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
rd=lambda P:K.from_dict({e[:2]:v for e,v in P.items()})
A,B,V,W=map(rd,(qa,qb,da,W0))
C=A.gcd(B)
R=[A//C,B//C,(A+B)//C,W*V,C]
N0=load(open('/tmp/mf25-resonance-D-exact-small.pkl','rb'))['q residual']
N=fmpq_poly([N0.get((0,j),0) for j in range(1+max(j for i,j in N0))])
S=[(list(F),F.degree()) for F,m in (N//N.gcd(N.derivative())).numer().factor()[1]]
print('exact projection norm factors',[d for F,d in S],flush=True)
def cv(v,p):return int(v)%p if isinstance(v,(int,fmpz)) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def part(U,h):
 a=[{} for _ in range(1+U.degrees()[0])]
 for (i,k),v in U.to_dict().items():a[i][k]=v
 return trim([fmpq_poly([D.get(i,0) for i in range(1+max(D,default=0))])%h for D in a])
def rec(a,m):
 B=isqrt(m//2)
 r,s,u,v=m,a,0,1
 while abs(s)>B:
  q,r,s=r//s,s,r%s
  u,v=v,u-q*v
 if 0<abs(v)<=B and (a*v-s)%m==0:return fmpq(s,v)
results=[]
for coeffs,d in S:
 if not d%2:continue
 h=fmpq_poly(coeffs); U=[part(T,h) for T in R]
 print('exact degrees of high residuals at r factor',d,[len(A)-1 for A in U[:3]],flush=True)
 def rank_good(p):
  M=fmpz_mod_poly_ctx(p);B=M(coeffs)
  for f,m in B.factor()[1]:
   if m!=1:continue
   E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD');P=fq_default_poly_ctx(E)
   def rd(A):return P([E([int(x) for x in M([cv(v,p) for v in y])%f]) for y in A])
   V=list(map(rd,U[:3]))
   if V[0].degree()!=len(U[0])-1:continue
   yield V[0].gcd(V[1]).gcd(V[2]).degree(), p,f.degree()
 k,p,fd=min(rank_good(65537))
 print('good-place exact upper bound',k,p,fd,flush=True)
 if k==0:
  results.append((coeffs,[]))
  continue
 def reduce(p):
  M=fmpz_mod_poly_ctx(p);H=M(coeffs)
  if H.degree()!=d:return
  V=[trim([M([cv(v,p) for v in y])%H for y in A]) for A in U[:3]]
  def gcd(A,B):
   A,B=A[:],B[:]
   while B:
    W,i,_=B[-1].xgcd(H)
    if W!=1:raise ValueError('nonunit')
    B=[x*i%H for x in B]
    while A and len(A)>=len(B):
     c=A[-1];s=len(A)-len(B)
     for j,x in enumerate(B):A[s+j]=(A[s+j]-c*x)%H
     trim(A)
    A,B=B,A
   return A
  L=gcd(gcd(V[0],V[1]),V[2])
  if len(L)==k+1 and L[-1]==1:return [int(c[i]) for c in L[:-1] for i in range(d)]
 def rem(A,H):
  A=A[:]
  while A and len(A)>=len(H):
   c=A[-1];s=len(A)-len(H)
   for i,v in enumerate(H):A[i+s]=(A[i+s]-c*v)%h
   trim(A)
  return A
 n=0;p=1000000033;m=1;X=[0]*(d*k)
 while n<240:
  p+=2
  while not fmpz(p).is_prime():p+=2
  try:Y=reduce(p)
  except (ValueError,ZeroDivisionError,ArithmeticError):continue
  if Y is None:continue
  u=pow(m,-1,p);X=[x+m*((y-x)*u%p) for x,y in zip(X,Y)];m*=p;n+=1
  if n%4:continue
  L=[rec(x,m) for x in X]
  if any(x is None for x in L):continue
  B=[fmpq_poly(L[i*d:(i+1)*d]) for i in range(k)]+[fmpq_poly([1])]
  if any(rem(A,B) for A in U[:3]):continue
  guard=not rem(U[3],B); common=not rem(U[4],B)
  print('exact common divisor verified',k,'CRT primes',n,'divides guard',guard,'divides common curve C',common,flush=True)
  results.append((coeffs,[list(x) for x in B]))
  dump(results,open('/tmp/mf25-resonance-D-q-offcurve-odd-exact.pkl','wb'))
  assert guard or common
  break
 else:raise AssertionError('not found')
