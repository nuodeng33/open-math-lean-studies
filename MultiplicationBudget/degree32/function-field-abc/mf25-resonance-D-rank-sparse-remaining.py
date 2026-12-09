from pickle import load
from flint import fmpz,fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
from itertools import combinations
import sys
ctx.threads=1
j=int(sys.argv[1]) if len(sys.argv)>1 else 2
_,G0,_,M0=load(open('/tmp/mf25-resonance-compact-D-normal-jacobian.pkl','rb'))
data=load(open('/tmp/mf25-resonance-D-rank-sparse-odd'+str(j)+'.pkl','rb'))
def cv(v,p):return int(v)%p if isinstance(v,(int,fmpz)) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
for F,B in data:
 if not B:continue
 h=fmpq_poly(F)
 def parts(D):
  Q={}
  for (i,k,*_),v in D.items():Q.setdefault(i,{})[k]=v
  return [fmpq_poly([Q.get(j,{}).get(i,0) for i in range(1+max(Q.get(j,{}),default=0))])%h for j in range(1+max(Q,default=-1))]
 def red(A):
  A=A[:]
  while A and not A[-1]:A.pop()
  while len(A)>=len(B):
   c=A[-1];s=len(A)-len(B)
   for k,v in enumerate(B):A[s+k]=(A[s+k]-c*fmpq_poly(v))%h
   while A and not A[-1]:A.pop()
  return A
 g=red(parts(G0))
 if not g:
  print('r degree',h.degree(),'whole b candidate excluded exactly by guard',flush=True);continue
 X=[[red(parts(q)) for q in row] for row in M0]
 for prime in (65537,65539,65543):
  Q=fmpz_mod_poly_ctx(prime);Fq=Q(F)
  passed=False
  for pr,m in Fq.factor()[1]:
   if m!=1:continue
   E=fq_default_ctx(modulus=pr,fq_type='FQ_NMOD');L=fq_default_poly_ctx(E)
   def rd(A):return L([E([int(x) for x in Q([cv(v,prime) for v in c])%pr]) for c in A])
   try:Z=rd(B);M=[[rd(A) for A in rr] for rr in X]
   except ValueError:continue
   if Z.degree()!=len(B)-1:continue
   for (a,b),(c,d) in ((v,w) for v in combinations(range(3),2) for w in combinations(range(3),2)):
    Z=Z.gcd(M[a][c]*M[b][d]-M[a][d]*M[b][c])
   print('r degree',h.degree(),'b dimension',len(B)-1,'good place',prime,pr.degree(),'rank-drop quotient bound',Z.degree(),flush=True)
   if Z.degree()==0:passed=True;break
  if passed:break
