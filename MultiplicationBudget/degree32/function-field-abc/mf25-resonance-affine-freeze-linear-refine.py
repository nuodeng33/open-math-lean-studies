"""Use the linear freeze row on its leading-coefficient curve, before b-resultants."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
K=fmpq_mpoly_ctx.get(('b','r','J0'))
n,G0,R0=load(open('/tmp/mf25-resonance-one-parameter-common-zero.pkl','rb'))
rd=lambda d:K.from_dict({e[:3]:a for e,a in d.items()})
G=rd(G0);R={k:rd(v) for k,v in R0.items()}
def c(f,i):return K.from_dict({(a,b,0):v for (a,b,j),v in f.to_dict().items() if j==i})
T=R.pop('freeze'); C=c(T,2); A=c(T,1)%C; B=c(T,0)%C
def red(f):
 d=f.degrees()[2]
 P=K.constant(0);a=K.constant(1)
 for i in range(d,-1,-1):
  P=((-B)*P+(c(f,i)%C)*a)%C
  a=(a*A)%C
 return P
def fac(f):return [(k.degrees(),e,str(k) if k.total_degree()<9 else '') for k,e in f.factor()[1]]
def sat(f,g):
 while f and (q:=f.gcd(g)).total_degree()>0:f=f//q
 return f
g=red(G); print('curve',C.degrees(),'a/b/g',A.degrees(),B.degrees(),g.degrees(),flush=True)
Z={k:red(v) for k,v in R.items()}
for k,f in Z.items():print(k,f.degrees(),len(f.to_dict()),flush=True)
b0=C.resultant(A,'b'); b1=C.resultant(B,'b')
deg_free=b0.gcd(b1)
print('a=b=0 r support',fac(deg_free),flush=True)
gR=C.resultant(g,'b')
Rr=None
for k in (19,18,15):
 f=Z[k]
 H=C.resultant(f,'b')
 Rr=H if Rr is None else Rr.gcd(H)
 print('b norm then gcd',k,Rr.degrees(),fac(Rr),flush=True)
 dump((C.to_dict(),A.to_dict(),B.to_dict(),g.to_dict(),gR.to_dict(),{k:z.to_dict() for k,z in Z.items()},Rr.to_dict(),deg_free.to_dict()),open('/tmp/mf25-resonance-affine-freeze-linear-refine.pkl','wb'))
