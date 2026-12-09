from pickle import load
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-faces.pkl','rb'))
for L in ('0','1/2'):
 F,_=D['1',L];G=fmpq_poly()
 for P in F:
  A={}
  for (i,j,k),v in P.items():A[k]=A.get(k,0)+v*fmpq(2,3)**i*fmpq(-1,5)**j
  B=fmpq_poly([A.get(k,0)for k in range(1+max(A,default=-1))])
  G=G.gcd(B)
 print('b-only k=1, l sample',L,'forced r,U=2/3,-1/5 gives exact residual q gcd:',G,flush=True)
