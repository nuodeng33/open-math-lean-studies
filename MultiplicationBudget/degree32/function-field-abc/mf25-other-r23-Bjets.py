from pickle import load
from flint import fmpq,fmpq_mpoly_ctx
V=fmpq_mpoly_ctx.get(('r','h','u','k'));r,h,u,k=V.gens()
D=load(open('/tmp/mf25-other-r23-charts.pkl','rb'))
for g in ('13','14'):
 P={n:V.from_dict(Z)for n,(sh,Z)in D[g].items()}
 S,T,A=map(P.get,('s0','guard','qpivot'))
 B=(S-A)//u if g=='13'else S-u*A
 assert S==A+u*B if g=='13' else S==u*A+B
 assert all(e[2]==0 for e in B.to_dict())
 L,E=B.factor()
 print(g,[(str(f) if f.total_degree()<10 else f.degrees(),d,f(fmpq(2,3),0,0,0))for f,d in E],flush=True)
 H,C=B.factor()[1][0][0],None
 C=B//(h*h)
 assert B==h*h*C and C(fmpq(2,3),0,0,0)!=0
 def axis(F):
  return V.from_dict({e:c for e,c in F.to_dict().items()if e[1]==0})
 g0=axis(S).gcd(axis(T))
 print(g,'h=0 S,T exact gcd',g0,flush=True)
 assert g0.degrees()[0]==0
