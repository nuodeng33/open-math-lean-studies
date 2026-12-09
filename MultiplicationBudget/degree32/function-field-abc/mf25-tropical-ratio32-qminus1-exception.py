from pickle import load
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
A,C,_=load(open('/tmp/mf25-tropical-ratio32-qminus1-centers.pkl','rb'))
T,X,Y,V=load(open('/tmp/mf25-tropical-ratio32-qminus1-guard.pkl','rb'))
p=fmpq(-5,18)
def poly(F):
 E={}
 for (i,j,*_),v in F.items():E[j]=E.get(j,0)+v*p**i
 return fmpq_poly([E.get(j,0)for j in range(1+max(E,default=-1))])
T0=poly(T)
G=poly(T).gcd(poly(X))
D=T0
for e in V:D=D.gcd(poly(e[4]))
print('conic at rational L has roots',[(str(f),m)for f,m in T0.numer().factor()[1]],flush=True)
print('pivot, rank gcd',G,D,flush=True)
from flint import fmpq_mpoly_ctx
K=fmpq_mpoly_ctx.get(('M','q'))
def red(F):
 E={}
 for (i,j,k),v in F.items():E[j,k]=E.get((j,k),0)+v*p**i
 return K.from_dict(E)
A=list(map(red,A));R=[A[3].resultant(F,'q')for F in A[:3]]
G=R[0].gcd(R[1]).gcd(R[2])
print('full qminus1 projected M support after L exception',[(str(f),m)for f,m in G.factor()[1]],flush=True)
