from pickle import load
from flint import fmpz,fmpq_mpoly_ctx,fmpq_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
models=load(open('/tmp/mf25-resonance-infinity-J-only-finite-odd-exact.pkl','rb'))
V0,_,G0=load(open('/tmp/mf25-resonance-infinity-J-only-centers.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
rd=lambda P:K.from_dict({e[:2]:v for e,v in P.items()})
W,C=map(rd,(W0,G0))
def rem(A,H,B):
 A=A[:]
 while A and not A[-1]:A.pop()
 while len(A)>=len(B):
  c=A[-1];d=len(A)-len(B)
  for i,w in enumerate(B):A[d+i]=(A[d+i]-c*w)%H
  while A and not A[-1]:A.pop()
 return A
def parts(P,H):
 Z={}
 for (i,j),v in P.to_dict().items():Z.setdefault(i,{})[j]=v
 return [fmpq_poly([Z.get(i,{}).get(j,0) for j in range(1+max(Z.get(i,{}),default=0))])%H for i in range(1+max(Z))]
for F,BB in models:
 if not BB:continue
 H=fmpq_poly(F);B=list(map(fmpq_poly,BB))
 print('r degree',H.degree(),'B degree',len(B)-1,'W residue zero',not rem(parts(W,H),H,B),'projected C residue zero',not rem(parts(C,H),H,B),flush=True)
 if len(B)==3:
  D=(B[1]**2-4*B[0])%H
  print('exact B discriminant zero',not D,flush=True)
 for p in (65537,65539,65543):
  Q=fmpz_mod_poly_ctx(p);h=Q(F)
  def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,p)%p
  for t,m in h.factor()[1]:
   if m!=1:continue
   E=fq_default_ctx(modulus=t,fq_type='FQ_NMOD');P=fq_default_poly_ctx(E)
   def rr(X):return P([E([int(v) for v in Q([cv(c) for c in x])%t]) for x in X])
   V=rr(B); Z,CC=rr(parts(W,H)),rr(parts(C,H))
   print('good',p,t.degree(),'B factor degrees',[(y.degree(),e) for y,e in V.factor()[1]],'gcd BW and BC',V.gcd(Z).degree(),V.gcd(CC).degree(),flush=True)
p61=load(open('/tmp/mf25-resonance-D-q-curve-odd61.pkl','rb'))
for F,BB in models:
 if not BB:continue
 X=fmpq_poly(F);B=list(map(fmpq_poly,BB));d=len(B)-1
 b=-B[-2]/d
 from math import comb
 assert all((B[i]-comb(d,i)*(-b)**(d-i))%X==0 for i in range(d))
 print('exact repeated single b at degree',X.degree(),'and W zero at b?',not rem(parts(W,X),X,[-b,fmpq_poly([1])]),'same saved r61 b?',b==fmpq_poly(p61),flush=True)
