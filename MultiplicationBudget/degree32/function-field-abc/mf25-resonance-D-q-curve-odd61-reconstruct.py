from pickle import load,dump
from flint import fmpq, fmpq_poly, fmpz, fmpz_mod_poly_ctx, ctx
from math import isqrt
ctx.threads=1
F0,_,G0,T0=load(open('/tmp/mf25-resonance-D-q-curve-elim.pkl','rb'))
P0=next(coeffs for coeffs,m in load(open('/tmp/mf25-resonance-D-q-curve-exact-support.pkl','rb'))[1] if len(coeffs)==62)
P=fmpq_poly(P0)
def parts(U):
 R={}
 for (i,j,_,__),v in U.items():R.setdefault(i,{})[j]=v
 return [[R.get(i,{}).get(j,0) for j in range(1+max(R.get(i,{}),default=0))] for i in range(1+max(R))]
A0=parts(F0);B0=parts(G0);T=parts(T0[0])
def cv(v,p):
 return int(v)%p if isinstance(v,(int,fmpz)) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def bmod(p):
 Q=fmpz_mod_poly_ctx(p);M=Q(P0)
 def red(X):return trim([Q([cv(v,p) for v in y])%M for y in X])
 if M.degree()!=61:return
 A,B=red(A0),red(B0)
 if len(A)!=len(A0) or len(B)!=len(B0):return
 while B:
  o,i,j=B[-1].xgcd(M)
  if o!=1:return
  B=[x*i%M for x in B]
  while A and len(A)>=len(B):
   t=A[-1];s=len(A)-len(B)
   for j,w in enumerate(B):A[s+j]=(A[s+j]-t*w)%M
   trim(A)
  A,B=B,A
 if len(A)==2 and A[1]==1:return [-int(A[0][i])%p for i in range(61)]
def reconstruct(a,m):
 B=isqrt(m//2)
 r,s,u,v=m,a,0,1
 while abs(s)>B:
  q,r,s=r//s,s,r%s
  u,v=v,u-q*v
 if 0<abs(v)<=B and (a*v-s)%m==0:
  return fmpq(s,v)
def ev(b,X):
 y=fmpq_poly()
 for c in reversed(X):y=(y*b+fmpq_poly(c))%P
 return y
C=[0]*61;m=1;cnt=0
p=1000000007
while cnt<200:
 p+=2
 while not fmpz(p).is_prime():p+=2
 try:R=bmod(p)
 except (ValueError,ZeroDivisionError,ArithmeticError):continue
 if R is None:continue
 h=pow(m,-1,p)
 C=[c+m*((k-c)*h%p) for c,k in zip(C,R)];m*=p;cnt+=1
 if cnt%4:continue
 print('CRT moduli',cnt,'bits',m.bit_length(),flush=True)
 L=[reconstruct(c,m) for c in C]
 if any(v is None for v in L):continue
 b=fmpq_poly(L)
 if ev(b,A0) or ev(b,B0):continue
 dump(list(b),open('/tmp/mf25-resonance-D-q-curve-odd61-root-only.pkl','wb'))
 print('exact verified b reconstructed',len(str(b[0])),flush=True)
 assert ev(b,T)==0
 print('exact Q(r) guard root satisfies first q resultant; no other b by certified modular bound',flush=True)
 dump(list(b),open('/tmp/mf25-resonance-D-q-curve-odd61.pkl','wb'))
 break
else:raise AssertionError('not reconstructed in allocated bound')
