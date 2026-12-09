from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
C0,a0,b0,R0,V=load(open('/tmp/mf25-resonance-infinity-q-only-C6-rank-data.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
rd=lambda P:K.from_dict({e[:2]:v for e,v in P.items()})
C,a,R=map(rd,(C0,a0,R0));out={}
for name,G in [('J denominator',a),('s0 intercept',R),('rank',rd(V[1][4]))]:
 N=C.resultant(G,'b');assert N
 t=N.to_dict()
 X=fmpq_poly([t.get((0,i),0) for i in range(N.degrees()[1]+1)])
 S=[(list(f),f.degree()) for f,m in (X//X.gcd(X.derivative())).numer().factor()[1]]
 print(name,'exact r norm degree',X.degree(),'support degrees',[d for f,d in S],flush=True)
 if name=='rank':
  for p in (65537,65539):
   M=nmod_mpoly_ctx.get(('b','r'),p);Q=fmpz_mod_poly_ctx(p)
   def cv(v):return int(v)%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
   rr=lambda P:M.from_dict({e[:2]:cv(v) for e,v in P.items()})
   C1=rr(C0); Y=None
   for T in V:
    Z=C1.resultant(rr(T[4]),'b')
    Y=Z if Y is None else Y.gcd(Z)
   Z=Q([int(Y[(0,i)])for i in range(Y.degrees()[1]+1)])
   S=[(f,d) for f,d in S if Q(f).degree()!=d or not Z%Q(f)]
   print('rank support good-prime pruned',p,[d for f,d in S],flush=True)
 out[name]=S
 dump(out,open('/tmp/mf25-resonance-infinity-q-only-C6-norms.pkl','wb'))
