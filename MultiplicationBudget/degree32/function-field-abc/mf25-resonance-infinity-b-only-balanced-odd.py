from pickle import load,dump
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
C0,a0,b0,M=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-guard.pkl','rb'))
_,U0,F0=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-finite-projection.pkl','rb'))
ST=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-norms.pkl','rb'))
def coeff(P,H,sw=False):
 X={}
 for e,v in P.items():
  s,t=e[:2]
  j,k=(s,t) if sw else (t,s)
  X.setdefault(j,{})[k]=v
 return [fmpq_poly([X.get(j,{}).get(k,0)for k in range(1+max(X.get(j,{}),default=0))])%H for j in range(1+max(X,default=-1))]
def trim(L):
 while L and not L[-1]:L.pop()
 return L
def gcd(A,B,H):
 A,B=trim(A[:]),trim(B[:])
 while B:
  d,u,v=B[-1].xgcd(H);assert d==1
  B=[x*u%H for x in B]
  while A and len(A)>=len(B):
   r=A[-1];j=len(A)-len(B)
   for i,v in enumerate(B):A[j+i]=(A[j+i]-r*v)%H
   trim(A)
  A,B=B,A
 return A
out={}
for name,S in [('rank',[M[i][4]for i in range(len(M))]),('V denominator',[a0]),('off curves',U0)]:
 for h,d in ST.get(name,F0):
  if not d%2:continue
  H=fmpq_poly(h)
  A=coeff(C0,H) if name!='off curves' else []
  for P in S:A=gcd(A,coeff(P,H,name=='off curves'),H)
  if A:
   g,u,v=A[-1].xgcd(H);assert g==1
   A=[x*u%H for x in A]
  print(name,'r=',H,'exact U gcd',A,flush=True)
  out[name,tuple(h)]=[list(q)for q in A]
dump(out,open('/tmp/mf25-resonance-infinity-b-only-balanced-odd.pkl','wb'))
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
for (name,h),B in out.items():
 if name!='rank' or len(B)!=3:continue
 H=fmpq_poly(list(h));a,b,c=map(fmpq_poly,B)
 d=(b*b-4*a*c)%H
 print('exact discriminant zero?',not d,flush=True)
 for p in (65537,65539,65543,65551,65557,65563):
  Q=fmpz_mod_poly_ctx(p); U=Q(list(h))
  done=False
  for f,m in U.factor()[1]:
   if m!=1:continue
   E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD');P=fq_default_poly_ctx(E)
   def cv(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
   X=P([E([int(v) for v in Q([cv(x)for x in D])%f])for D in (a,b,c)])
   if X.degree()==2 and X.is_irreducible():
    print('irreducible U witness prime',p,'r place degree',f.degree(),flush=True)
    done=True;break
  if done:break
V0,_,_=load(open('/tmp/mf25-resonance-infinity-b-only-balanced-centers.pkl','rb'))
G=fmpq_poly()
for P in V0:
 D={}
 for (i,j,k),v in P.items():
  if j==0:D[k]=D.get(k,0)+v*fmpq(2,3)**i
 T=fmpq_poly([D.get(k,0)for k in range(max(D,default=-1)+1)])
 G=G.gcd(T)
print('r=2/3,U=0 exact V gcd',G,flush=True)
