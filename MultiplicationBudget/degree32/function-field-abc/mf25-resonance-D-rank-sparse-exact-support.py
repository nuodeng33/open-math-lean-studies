from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq_poly,nmod_mpoly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
C0,G0,V=load(open('/tmp/mf25-resonance-D-rank-sparse.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
rd=lambda P:K.from_dict({e[:2]:v for e,v in P.items()})
C,G=map(rd,(C0,G0))
out={}
for j,k in ((2,3),(1,0)):
 F=rd(V[j]);T=rd(V[k])
 N=C.resultant(F,'b')
 print('exact norm',j,N.degrees(),flush=True)
 co=N.to_dict()
 D=fmpq_poly([co.get((0,i),0) for i in range(N.degrees()[1]+1)])
 S=[(list(f),f.degree()) for f,m in (D//D.gcd(D.derivative())).numer().factor()[1]]
 print('exact first norm factors',j,[n for f,n in S],flush=True)
 for p in (65537,65539,65543):
  M=nmod_mpoly_ctx.get(('b','r'),p);Z=fmpz_mod_poly_ctx(p)
  def cv(v):return int(v)%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
  rr=lambda P:M.from_dict({e[:2]:cv(v) for e,v in P.items()})
  N1=rr(C0).resultant(rr(V[k]),'b')
  Q=Z([int(N1[(0,i)]) for i in range(N1.degrees()[1]+1)])
  S=[(f,d) for f,d in S if Z(f).degree()!=d or not (Q%Z(f))]
  print(j,p,'remaining possible exact factors',[d for f,d in S],flush=True)
 out[j]=S
 dump(out,open('/tmp/mf25-resonance-D-rank-sparse-exact-support.pkl','wb'))
