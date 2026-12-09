from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
Z=load(open('/tmp/mf25-tropical-br-ratio2-q-pole-windows.pkl','rb'))
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v'))
Slope={e[:2]+(0,e[3]):c for e,c in X['s0'][1].items()if e[2]==1}
def tr(F,w):
 (a,b),(c,d)=w
 D={(i,j,a*l+c*k,b*l+d*k):v for (i,j,k,l),v in F.items()}
 s=min(e[2]for e in D);t=min(e[3]for e in D)
 return K.from_dict({(i,j,k-s,l-t):v for(i,j,k,l),v in D.items()})
p=(fmpq(-1,6),fmpq(-592,189),0,0);B0,U0=p[:2]
def jet(F,n):
 E={}
 for (i,j,k,l),v in F.to_dict().items():
  i,j,k,l=map(int,(i,j,k,l));d=k+l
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
for name,w in [('m1-mhalf',((2,1),(-1,-1))),('m2-m1',((1,1),(-2,-1))),('below-m2',((1,0),(-2,-1)))]:
 S,T=[K.from_dict(Z[name][k][1])for k in ('S','T')];A=tr(Slope,w)
 n=8
 F,G,H=map(lambda F:jet(F,n),(S,T,A))
 s=[fmpq(0)];t=s[:]
 a,b,c,d=[X.get(e,0)for X in (F,G)for e in ((1,0,0),(0,1,0))]
 det=a*d-b*c;assert det
 for j in range(1,n+1):
  e=ev(F,s,t,j)[j];f=ev(G,s,t,j)[j]
  s.append((b*f-d*e)/det);t.append((c*e-a*f)/det)
 V=ev(H,s,t,n);d=next((i for i,c in enumerate(V)if c),None)
 print(name,'exact nonzero slope after restricting graph to u=v=t, first degree',d,flush=True)
 assert d is not None
