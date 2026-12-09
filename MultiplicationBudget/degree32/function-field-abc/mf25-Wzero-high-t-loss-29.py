"""Check the sole odd z residue of the bounded W-zero t loss."""
from flint import ctx,fmpq_mpoly_ctx,fmpq_poly
from pickle import load,dump
from sys import argv
ctx.threads=1
mode=argv[1] if len(argv)>1 else 'k'
names,T1,T0,G,P,A,N=load(open(f'/tmp/mf25-Wzero-high-t-loss-active-{mode}.pkl','rb'))
_,W,D,V=load(open(f'/tmp/mf25-Wzero-high-exceptional-z-{mode}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names)
R=[x for x,m in K.from_dict(N).factor()[1] if x.degrees()[0]==29];assert len(R)==1
F=R[0].to_dict();f=fmpq_poly([F.get((j,0,0,0,0,0),0) for j in range(30)])
def inv(x):
 h,u,_=x.xgcd(f);assert h.degree()==0
 return (u/h[0])%f
def zu(D):
 assert all(not any(k[1:]) for k in D)
 return fmpq_poly([D.get((i,0,0,0,0,0),0) for i in range(max(k[0] for k in D)+1)])%f
g=-zu(T0)*inv(zu(T1))%f
assert zu(G)
gp=[fmpq_poly([1])]
for i in range(3):gp.append(gp[-1]*g%f)
def trim(X):
 while X and not X[-1]:X.pop()
 return X
def ev(D):
 A={}
 for (z,k,s,q,t,tau),c in D.items():
  assert not any((s,t,tau))
  A.setdefault(q,{}).setdefault(k,{})[z]=c
 out=[]
 for q in range(max(A,default=-1)+1):
  y=fmpq_poly()
  for k,r in A.get(q,{}).items():
   y=(y+fmpq_poly([r.get(j,0) for j in range(max(r)+1)])*gp[k])%f
  out.append(y)
 return trim(out)
def rem(A,B):
 A=A[:];u=inv(B[-1])
 while len(A)>=len(B):
  j=len(A)-len(B);z=(A[-1]*u)%f
  for i,x in enumerate(B):A[i+j]=(A[i+j]-x*z)%f
  trim(A)
 return A
def gcd(A,B):
 while B:A,B=B,rem(A,B)
 return A
U=ev(P);V0=ev(A);GG=gcd(U,V0)
print(mode,'q intercept and affine-s determinant',len(U)-1,len(V0)-1,'common degree',len(GG)-1,flush=True)
def c(d,i,e):return {v[:i]+(0,)+v[i+1:]:x for v,x in d.items() if v[i]==e}
Z=GG
for n in (23,19):
 for e in (0,1):
  Z=gcd(Z,ev(c(V[n],2,e)))
print('simultaneous s loss and intercepts, exact remaining q degree',len(Z)-1,flush=True)
assert U
