from pickle import load
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
G,U,S=load(open('/tmp/mf25-resonance-infinity-q-only-finite-projection.pkl','rb'))
for c,d in S:
 if d%2==0:continue
 assert d==1
 r=-fmpq(c[0],c[1])
 def poly(V):
  A={}
  for (i,j),v in V.items():A[i]=A.get(i,0)+v*r**j
  return fmpq_poly([A.get(i,0)for i in range(max(A,default=-1)+1)])
 C=poly(G);A,B,D=map(poly,U)
 T=A.gcd(B).gcd(D)
 while T and (g:=T.gcd(C)).degree()>0:T=T//g
 print('odd r support',r,'remaining off-component b polynomial',T,flush=True)
V0,_,_=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
b=fmpq(1,3);r=fmpq(1,3)
H=fmpq_poly()
for V in V0:
 D={}
 for (i,j,k,*_),v in V.items():D[k]=D.get(k,0)+v*b**i*r**j
 F=fmpq_poly([D.get(k,0)for k in range(max(D,default=-1)+1)])
 H=H.gcd(F)
print('exact common J gcd at',b,r,H,'support',[str(T) for T,m in H.numer().factor()[1]],flush=True)
