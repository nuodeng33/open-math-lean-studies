from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,D=load(open('/tmp/mf25-generic-lost-s23-scout.pkl','rb'))
R=load(open('/tmp/mf25-generic-lost-s23-J-resultants.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);v=ns.index('J0');x=K.gens()[v]
def deg(P):return P.degrees()[v]if P else -1
def lc(P,k):return K.from_dict({e[:v]+(0,)+e[v+1:]:w for e,w in P.to_dict().items()if e[v]==k})
for n,(Y0,P,L0,G0) in D.items():
 Y=K.from_dict(Y0);L=[K.from_dict(f)for f in L0];GG=K.from_dict(G0)
 _,C=R[n];C=K.from_dict(C)
 for F,j in C.factor()[1]:
  def rem(A,B):
   k=deg(A);d=deg(B);c=lc(B,d)
   while A and k>=d:
    A=(c*A-lc(A,k)*B*x**(k-d))%F;k=deg(A)
   return A
  def gcd(A,B):
   A=A%F;B=B%F
   while B:A,B=B,rem(A,B)
   return A
  H=gcd(gcd(Y,L[0]),L[1])
  print(n,'plane factor',F.degrees(),'generic J gcd',deg(H),'guard divisible',not rem(GG%F,H) if H else None,flush=True)
