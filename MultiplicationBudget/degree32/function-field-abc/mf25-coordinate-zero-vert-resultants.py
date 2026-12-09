from pickle import load
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
from collections import defaultdict
from sympy import symbols,Poly,QQ,groebner,Integer
ctx.threads=1
N=('b','r','J','q');t=symbols('t')
D=load(open('/tmp/mf25-coordinate-zero-strata-scout.pkl','rb'))
R=load(open('/tmp/mf25-coordinate-zero-strata-resultants.pkl','rb'))
for fixed,(e,res,g0)in R.items():
 var=N.index(e);ix=[i for i in range(4) if N[i] not in (fixed,e)]
 yn=tuple(N[i]for i in ix);K=fmpq_mpoly_ctx.get(yn);xx=symbols(' '.join(yn))
 def coeffs(F):
  U=defaultdict(dict)
  for a,c in F.items():U[a[var]][tuple(a[i]for i in ix)]=c
  return [K.from_dict(L)for n,L in sorted(U.items())]
 P=sorted([f for n in ('19','18','15')for f in coeffs(D[fixed][n])],key=lambda f:len(f.to_dict()))
 W,=coeffs(D[fixed]['W'])
 L=[]
 for v in yn:
  G=K.constant(0)
  for j in range(1,len(P)):
   G=G.gcd(P[0].resultant(P[j],v))
   if G and G.total_degree()==0:break
  assert G
  print(fixed,v,[(str(f),m)for f,m in G.factor()[1]],flush=True)
  L.append(G)
 def sy(f):return Poly.from_dict({a:QQ(str(c))for a,c in f.to_dict().items()},*xx,domain=QQ).as_expr()
 # First remove only powers supported on the W=0 boundary.
 B=groebner([*[sy(f)for f in L+P],t*sy(W)-1],t,*xx,domain=QQ,order='grevlex')
 print('vertical',fixed,'guarded basis',[g.as_expr() for g in B.polys[:10]],flush=True)
 assert B.contains(Integer(1))
