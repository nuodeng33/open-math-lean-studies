from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
V0,_,_=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
b0,r0=fmpq(-1,36),fmpq(1,3)
def evJ(P):
 A=[fmpq(0)]*3
 for (b,r,J,*_),v in P.items():A[J]+=v*b0**b*r0**r
 return A
c,b,a=evJ(V0[0]);assert a and b*b==4*a*c
J0=-b/(2*a)
W_r=sum(r*v*b0**b*r0**(r-1) for (b,r,*_),v in W0.items() if r)
assert W_r
print('ramified projection center',b0,r0,J0,'W_r',W_r,flush=True)
K=fmpq_mpoly_ctx.get(('x','y','h'))
def jet(P,n=2):
 d=max(e[4] for e in P);D={}
 for (i,j,k,_,l,*_),v in P.items():
  h=d-l
  if h>n:continue
  for r in range(min(n-h,j)+1):
   for J in range(min(n-h-r,k)+1):
    e=(r,J,h)
    D[e]=D.get(e,0)+comb(int(j),r)*comb(int(k),J)*v*b0**i*r0**(j-r)*J0**(k-J)
 return K.from_dict(D)
R=[]
for k in (19,18,15):
 P=jet(rows[k]);print('degree2 jet H',k,[str(f) for f,m in P.factor()[1]],flush=True);R.append(P)
print('binary resultant at z0',R[0].resultant(R[1],'y'),flush=True)
