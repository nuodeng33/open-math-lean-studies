"""Check the rational leading exceptions and linear residues on the q19 curve."""
from flint import fmpq, fmpq_mpoly_ctx,ctx
from pickle import load
ctx.threads=1
K=fmpq_mpoly_ctx.get(('b','r','J0')); b,r,J=K.gens()
D0,T0,Y0,_,_=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
_,G0,Z0=load(open('/tmp/mf25-resonance-one-parameter-common-zero.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
rd=lambda v:K.from_dict({k[:3]:a for k,a in v.items()})
Y={n:K.from_dict(x) for n,x in Y0.items()}; Z={n:rd(x) for n,x in Z0.items()}
W=rd(W);G=rd(G0);T=K.from_dict(T0)
def c(x,j):return K.from_dict({(a,b,0):v for (a,b,k),v in x.to_dict().items() if k==j})
def sub(x,y,g):return g.subs(x,fmpq(y))
def sat(x,g):
 while x and (d:=x.gcd(g)).total_degree()>0:x=x//d
 return x
C=c(Y[19],1).gcd(c(Y[19],0))
N=c(Y[18],1)*c(Y[15],0)-c(Y[18],0)*c(Y[15],1)
for r0 in (fmpq(1,3),fmpq(2,3)):
 R=lambda F:F.subs({'r':r0})
 B=R(C).gcd(R(N)); strong = R(W*c(T,2))
 B0=sat(B,strong)
 print('r',r0,'exact b gcd',B.degrees()[0], 'open irreducible degrees',[(f.degrees()[0],m) for f,m in B0.factor()[1]],flush=True)
 for F,m in B0.factor()[1]:
  if F.degrees()[0]!=1:continue
  a=F.to_dict();b0=-a.get((0,0,0),0)/a[(1,0,0)]
  V=lambda x:x.subs({'r':r0,'b':b0})
  U=V(Z[19]).gcd(V(Z[18])).gcd(V(Z[15])).gcd(V(T))
  print('r,b',r0,b0,'J gcd and guard-saturated',U,sat(U,V(G)),flush=True)
