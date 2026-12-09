from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
Z=load(open('/tmp/mf25-resonance-infinity-br-ratio2-three-cells-equal.pkl','rb')) if False else load(open('/tmp/mf25-tropical-br-ratio2-three-cells-equal.pkl','rb'))
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','a','b','d'));L,a,b,d=K.gens()
P={n:K.from_dict(T)for n,(e,T)in Z.items()}
x=fmpq(-7,81);y=fmpq(54,7);p=(x,0,0,y)
def face(P):return K.from_dict({e:c for e,c in P.to_dict().items()if e[1]==e[2]==0})
def sub(F):
 Z={}
 for (i,j,k,l),v in F.to_dict().items():
  if j==k==0:Z[0,0,0,l]=Z.get((0,0,0,l),0)+v*x**i
 return K.from_dict(Z)
H=P['H19'];V=face(H)
O={}
for n in ('H18r','H15r'):
 F=P[n];T=face(F);G=V.gcd(T)
 E=(V//G)*F-(T//G)*H
 assert not face(E)
 slopes=[sub(E.derivative(i).derivative(3))(*p)for i in (1,2)]
 print(n,'coeffs for derivative in d after dividing leading a,b',slopes,flush=True)
 O[n]=slopes
f,g=O.values()
assert f[0]*g[1]-f[1]*g[0]
print('endpoints and equal ratio unit normal rank', any(q[0]for q in (f,g)),any(q[1]for q in (f,g)),flush=True)
S,T=P['S'],P['T'];J=[[F.derivative(i)(*p)for i in (0,3)]for F in (S,T)]
(a0,b0),(c0,d0)=J;det=a0*d0-b0*c0;assert det
D={}
for (i,j,k,l),v in X['s0'][1].items():
 if k!=1:continue
 for t in range(i+1):
  e=tuple(map(int,(t,l+t-j,l+t,t)))
  D[e]=D.get(e,0)+v*comb(int(i),t)*fmpq(-1,6)**(i-t)
D={e:v for e,v in D.items()if v}
v1,v2=[min(e[i]for e in D)for i in (1,2)]
Q=K.from_dict({(i,j-v1,k-v2,l):v for(i,j,k,l),v in D.items()})
print('guard normal determinant',det,'normalized q slope at center',Q(*p),flush=True)
if not Q(*p):
 for k in (1,2):
  e,f=S.derivative(k)(*p),T.derivative(k)(*p)
  Lp=(b0*f-d0*e)/det;Dp=(c0*e-a0*f)/det
  print('q slope along guard derivative base',k,Q.derivative(k)(*p)+Q.derivative(0)(*p)*Lp+Q.derivative(3)(*p)*Dp,flush=True)
