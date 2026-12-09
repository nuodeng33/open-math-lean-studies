from pickle import load
from flint import fmpq_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
S=load(open('/tmp/mf25-resonance-infinity-q-only-W-exception-support.pkl','rb'))
L=next(f for f,m in S['Jden'] if len(f)==26);H=fmpq_poly(L)
z=fmpq_poly([0,1]); r=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
_,bi,_=bd.xgcd(H);b=bn*bi%H
V0,_,_=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
def cf(U):
 X=[fmpq_poly() for _ in range(max(e[2] for e in U)+1)]
 Y=[b**0]; Z=Y[:]
 for i in range(max(e[0] for e in U)):Y.append(Y[-1]*b%H)
 for i in range(max(e[1] for e in U)):Z.append(Z[-1]*r%H)
 for e,v in U.items():i,j,k,*_=e;X[k]=(X[k]+v*Y[i]*Z[j])%H
 while X and not X[-1]:X.pop()
 return X
A=list(map(cf,V0));print('exact J degrees', [len(X)-1 for X in A],flush=True)
for p in (65537,65539,65543,65551,65557):
 Q=fmpz_mod_poly_ctx(p);S=Q(L)
 for t,m in S.factor()[1]:
  if m!=1:continue
  K=fq_default_ctx(modulus=t,fq_type='FQ_NMOD');P=fq_default_poly_ctx(K)
  def cv(v):return int(v.numerator)*pow(int(v.denominator),-1,p)%p
  try:B=[P([K([int(v) for v in Q([cv(c) for c in C])%t]) for C in X])for X in A]
  except ValueError:continue
  G=P([])
  for X in B:G=G.gcd(X)
  print('place',p,t.degree(),'degrees',[X.degree() for X in B],'gcd',G.degree(),G.is_irreducible() if G.degree()>=1 else '-',flush=True)
a,c,e=A[1]
D=(c*c-4*a*e)%H
print('exact discriminant is zero?',not D,flush=True)
if not D:
 p=65543;Q=fmpz_mod_poly_ctx(p);P0=Q(L)
 print('degree-one discriminants:',[(int((-Q(t)[0]))%p, int(Q([int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in D])(-Q(t)[0]))) for t,m in P0.factor()[1] if t.degree()==1],flush=True)
