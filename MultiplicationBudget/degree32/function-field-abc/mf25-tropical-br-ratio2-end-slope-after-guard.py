from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
Z=load(open('/tmp/mf25-tropical-br-ratio2-q-pole-endpoints.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'))
p=(fmpq(-1,6),fmpq(-592,189),0,0);B0,U0=p[:2]
def jet(F,n):
 E={}
 for (i,j,k,l),v in F.to_dict().items():
  i,j,k,l=map(int,(i,j,k,l));d=k
  if d>n:continue
  for a in range(min(i,n-d)+1):
   for b in range(min(j,n-d-a)+1):
    e=(a,b,d);E[e]=E.get(e,0)+v*comb(i,a)*comb(j,b)*B0**(i-a)*U0**(j-b)
 return {e:v for e,v in E.items()if v}
def mult(A,B,n):
 X=[fmpq(0)]*(n+1)
 for i,x in enumerate(A[:n+1]):
  for j,y in enumerate(B[:n+1-i]):X[i+j]+=x*y
 return X
def ev(E,B,U,n):
 def powers(P):
  Q=[[fmpq(1)]]
  for j in range(n):Q.append(mult(Q[-1],P,n))
  return Q
 X,Y=map(powers,(B,U));R=[fmpq(0)]*(n+1)
 for (a,b,k),c in E.items():
  if sum((a,b,k))>n:continue
  for j,v in enumerate(mult(X[a],Y[b],n-k)):R[k+j]+=c*v
 return R
for name,(Z0,_,__) in Z.items():
 S,T,A=[K.from_dict(Z0[k][1])for k in ('S','T','a')]
 n=8
 F,G,H=map(lambda F:jet(F,n),(S,T,A))
 s=[fmpq(0)];t=s[:]
 a,b,c,d=[X.get(e,0)for X in (F,G)for e in ((1,0,0),(0,1,0))]
 det=a*d-b*c;assert det
 for j in range(1,n+1):
  e=ev(F,s,t,j)[j];f=ev(G,s,t,j)[j]
  s.append((b*f-d*e)/det);t.append((c*e-a*f)/det)
 V=ev(H,s,t,n);d=next((i for i,c in enumerate(V)if c),None)
 print(name,'exact nonzero slope after restricting graph to v=1,u=t, first degree',d,flush=True)
 assert d is not None
