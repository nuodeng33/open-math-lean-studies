from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from sympy import QQ,symbols,Matrix,Poly,cancel,factor
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
V=fmpq_mpoly_ctx.get(('B','U','q','h'));b,U,q,h=V.gens()
P={n:V.from_dict(F)for n,(e,F)in X.items()}
def cf(F,j,k):return V.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items()if e[j]==k})
H=P['19'];A=cf(H,3,0)
G={}
for n in ('18','15'):
 F=P[n];C=cf(F,3,0)
 # Their h=0 forms differ from H19 only by a Laurent monomial and scalar
 D=C.gcd(A);L=C//D;M=A//D
 R=F*M-H*L
 assert not R%h
 G[n]=R//h
 print(n,'reduced weights multipliers',M,L,flush=True)
u=fmpq(-592,189);b0=fmpq(-1,6);z=symbols('q')
def ev(F):
 D={}
 for (i,j,k,l),v in F.to_dict().items():
  if l==0:D[k]=D.get(k,0)+v*b0**i*u**j
 return Poly.from_dict({(k,):QQ(str(v))for k,v in D.items()},z,domain='QQ').as_expr()
F=[H,G['18']]
M=Matrix([[ev(T.derivative(j))for j in (0,1)]for T in F]);d=factor(M.det())
E=Matrix([ev(T.derivative(3))for T in F])
B=M.inv()*(-E);B=[cancel(x)for x in B]
print('pivot determinant',d,'first B,U coefficients',[factor(x)for x in B],flush=True)
for n,F in [*P.items(),('15 reduced',G['15'])]:
 v0=ev(F)
 v1=cancel(ev(F.derivative(3))+sum(ev(F.derivative(i))*B[i]for i in range(2)))
 print(n,'constant',factor(v0),'first variation',factor(v1),flush=True)
dump(({n:F.to_dict()for n,F in P.items()},{n:F.to_dict()for n,F in G.items()}),open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','wb'))
