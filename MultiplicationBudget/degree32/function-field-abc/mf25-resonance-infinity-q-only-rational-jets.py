from pickle import load
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,ctx
from itertools import combinations,product
from math import comb
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
V=fmpq_mpoly_ctx.get(('b','r','J','h'))
K=fmpq_mpoly_ctx.get(('Y','H')); Y,H=K.gens()
C=(fmpq(1,3),fmpq(1,3),fmpq(-3,2),fmpq(0))
rq=lambda P:V.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
def homog(P):
 d=P.degrees()[3]
 return V.from_dict({e[:3]+(d-e[3],):v for e,v in P.to_dict().items()})
W,D,S,N=map(rq,(W0,DD,S,N))
P,Q=S//W,N//D
F=[homog(rq(rows[i])) for i in (19,18,15)]+[W,homog(P),homog(Q),homog(rq(s0))]
J=[[X.derivative(j)(*C) for j in range(2)]for X in F[:3]]
for i,j in combinations(range(3),2):
 A=fmpq_mat([J[i],J[j]])
 if A.det():break
else:raise AssertionError('need new coordinates')
I=(i,j);I3=3-i-j;Ai=A.inv()
def jet(U,n):
 R={}
 for e,v in U.to_dict().items():
  h=e[3]
  if h>n:continue
  for a in range(min(e[0],n-h)+1):
   for b in range(min(e[1],n-h-a)+1):
    for c in range(min(e[2],n-h-a-b)+1):
     t=(a,b,c,h)
     k=v
     for z in range(3):k*=comb(int(e[z]),t[z])*C[z]**(e[z]-t[z])
     R[t]=R.get(t,0)+k
 return {e:v for e,v in R.items() if v}
def trim(U,n):return K.from_dict({e:v for e,v in U.to_dict().items() if sum(e)<=n})
def evalU(E,B,R,n):
 def pp(X,z):
  T=[K.constant(1)]
  for i in range(z):T.append(trim(T[-1]*X,n))
  return T
 S=[pp(X,n) for X in (B,R,Y,H)]
 Hh=K.constant(0)
 for e,c in E.items():
  if sum(e)>n:continue
  v=K.constant(c)
  for j,k in enumerate(e):v=v*S[j][k]
  Hh+=v
 return trim(Hh,n)
order=4
T=[jet(X,order) for X in F];B=K.constant(0);R=K.constant(0)
for n in range(1,order+1):
 X1=evalU(T[i],B,R,n);X2=evalU(T[j],B,R,n)
 uv=[]
 for k in (0,1):
  Z=-Ai[k,0]*X1-Ai[k,1]*X2
  uv.append(K.from_dict({e:v for e,v in Z.to_dict().items() if sum(e)==n}))
 B+=uv[0];R+=uv[1]
print('implicit pivot high row indices',I,'condition',I3,flush=True)
assert not evalU(T[i],B,R,order) and not evalU(T[j],B,R,order)
out=[evalU(T[k],B,R,order) for k in (I3,3,4,5,6)]
for lab,X in zip(('third high','W','P_h','Q_h','s0_h'),out):
 data=X.to_dict()
 o=min((sum(e)for e,v in data.items()),default=-1)
 V=K.from_dict({e:v for e,v in data.items() if sum(e)==o})
 print(lab,'leading total degree',o,'factors',[(str(G),m) for G,m in V.factor()[1]],flush=True)
 if lab=='third high':
  for n in range(max(o,0)+1,order+1):
   V=K.from_dict({e:v for e,v in data.items() if sum(e)==n})
   print('high additional degree',n,'factors',[(str(G),m) for G,m in V.factor()[1]],flush=True)
from pickle import dump
dump(([X.to_dict() for X in out],B.to_dict(),R.to_dict()),open('/tmp/mf25-resonance-infinity-q-only-rational-jets.pkl','wb'))
