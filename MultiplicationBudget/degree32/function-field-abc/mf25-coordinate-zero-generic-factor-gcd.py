from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
names=('b','r','J','q');K=fmpq_mpoly_ctx.get(names)
D=load(open('/tmp/mf25-coordinate-zero-strata-scout.pkl','rb'))
R=load(open('/tmp/mf25-coordinate-zero-strata-resultants.pkl','rb'))
O={}
for fixed,(e,res,g0)in R.items():
 var=names.index(e);x=K.gens()[var]
 F={n:K.from_dict(P)for n,P in D[fixed].items()}
 def deg(P):return P.degrees()[var] if P else -1
 def lc(P,k):return K.from_dict({tuple(0 if i==var else j for i,j in enumerate(a)):c for a,c in P.to_dict().items()if a[var]==k})
 for G,_ in K.from_dict(g0).factor()[1]:
  def rem(A,B):
   d=deg(B);L=lc(B,d);k=deg(A)
   while A and k>=d:
    A=(L*A-lc(A,k)*B*x**(k-d))%G
    k=deg(A)
   return A
  def gcd(A,B):
   A=A%G;B=B%G
   while B:A,B=B,rem(A,B)
   return A
  HH=gcd(gcd(F['19'],F['18']),F['15'])
  print(fixed,'projected factor',G.degrees(),'generic gcd degree',deg(HH),'guard zeros',[k for k in ('W','D','s0') if HH and not rem(F[k]%G,HH)],flush=True)
  O.setdefault(fixed,[]).append((G.to_dict(),HH.to_dict()))
dump(O,open('/tmp/mf25-coordinate-zero-generic-factor-gcd.pkl','wb'))
