from pickle import load
from flint import fmpq,fmpq_mat,fmpq_mpoly_ctx,ctx
from itertools import combinations,product
from math import comb
ctx.threads=1
V=fmpq_mpoly_ctx.get(('B','u','U','v'))
K=fmpq_mpoly_ctx.get(('Y','H')); Y,H=K.gens()
C=(fmpq(-1,6),fmpq(0),fmpq(-64,27),fmpq(-1,24))
D=load(open('/tmp/mf25-tropical-br-ratio2-qzero-critical.pkl','rb'))
F=[V.from_dict({(b,u,U,v):q for (b,U,u,v),q in D[n].items()})for n in ('H19','H18rr','H15rr','W','P','Q','S','T','H18r','H15r')]
S,T,Q=load(open('/tmp/mf25-tropical-br-ratio2-qzero-critical-guard.pkl','rb'))
F[:2]=[V.from_dict({(b,u,U,v):q for (b,U,u,v),q in J.items()})for J in (T,Q)]
J=[[X.derivative(j)(*C) for j in range(2)]for X in F[:3]]
for i,j in combinations(range(3),2):
 A=fmpq_mat([J[i],J[j]])
 if A.det():break
else:raise AssertionError('need new coordinates')
I=(i,j);I3=3-i-j;Ai=A.inv()
def jet(U,n):
 R={}
 for e,v in U.to_dict().items():
  for a in range(min(e[0],n)+1):
   for b in range(min(e[1],n-a)+1):
    for c in range(min(e[2],n-a-b)+1):
     for d in range(min(e[3],n-a-b-c)+1):
      t=(a,b,c,d);k=v
      for z in range(4):k*=comb(int(e[z]),t[z])*C[z]**(e[z]-t[z])
      R[t]=R.get(t,0)+k
 return {e:v for e,v in R.items()if v}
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
order=2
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
out=[evalU(T[k],B,R,order) for k in (I3,3,4,5,6,7,8,9)]
for lab,X in zip(('third high','W','P_h','Q_h','s0_h','T','H18r','H15r'),out):
 data=X.to_dict()
 o=min((sum(e)for e,v in data.items()),default=-1)
 V=K.from_dict({e:v for e,v in data.items() if sum(e)==o})
 print(lab,'leading total degree',o,'factors',[(str(G),m) for G,m in V.factor()[1]],flush=True)
 if lab=='third high':
  for n in range(max(o,0)+1,order+1):
   V=K.from_dict({e:v for e,v in data.items() if sum(e)==n})
   print('high additional degree',n,'factors',[(str(G),m) for G,m in V.factor()[1]],flush=True)
from pickle import dump
print('implicit u expansion',R,flush=True)
