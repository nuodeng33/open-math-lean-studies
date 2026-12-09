from pickle import load,dump
from flint import nmod_mpoly_ctx,fmpq_mpoly_ctx,ctx
ctx.threads=1
F0,H0,G0,T0=load(open('/tmp/mf25-resonance-D-q-curve-elim.pkl','rb'))
# GCD of norms is necessary support; roots may come from different b's.
for p in (65537,65539,0):
 K=nmod_mpoly_ctx.get(('b','r'),p) if p else fmpq_mpoly_ctx.get(('b','r'))
 def cv(v):
  if not p:return v
  return v%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
 def rd(P):return K.from_dict({e[:2]:cv(v) for e,v in P.items()})
 F,G=map(rd,(F0,G0));V=list(map(rd,T0))
 J=None;P=F.resultant(G,'b')
 for j,T in enumerate(V):
  Z=F.resultant(T,'b')
  J=Z if J is None else J.gcd(Z)
  if not p:dump((J.to_dict(),P.to_dict()),open('/tmp/mf25-resonance-D-q-curve-norm.pkl','wb'))
  print(p,j,'norm degree',Z.degrees()[1],'gcd degree',J.degrees()[1],flush=True)
 fac=lambda Z:[(X.degrees()[1],m,str(X) if X.degrees()[1]<7 else '') for X,m in Z.factor()[1]]
 if J:
  print(p,'all support',fac(J),flush=True)
  while (a:=J.gcd(P)).total_degree()>0:J=J//a
  print(p,'off guard-projected support',fac(J),flush=True)
