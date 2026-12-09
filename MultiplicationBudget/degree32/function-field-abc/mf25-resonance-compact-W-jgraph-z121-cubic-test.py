"""Rank bound without expanding the degree-121 algebraic q inverse."""
from pickle import load
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpq_mpoly_ctx,ctx
from sympy import nextprime
from math import comb
ctx.threads=1
K=fmpq_mpoly_ctx.get(('z','q'))
C,lc,D=load(open('/tmp/mf25-resonance-compact-W-jgraph-leading-pseudorem.pkl','rb'))
X,Rn=D['Q leading'];R=next(f.to_dict() for f,m in K.from_dict(Rn).factor()[1] if f.degrees()[0]==121)
_,_,_,H,_,_=load(open('/tmp/mf25-resonance-compact-W-jgraph-leading-parity.pkl','rb'))
_,JA,JB,_,_=load(open('/tmp/mf25-resonance-compact-W-slope-and-constant-loss.pkl','rb'))
_,_,HH,_,_,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
d={i:max(e[1] for e in F) for i,F in H.items()}
p=65521
for _ in range(14):
 p=int(nextprime(p));U=fmpz_mod_poly_ctx(p)
 def cv(a):
  if isinstance(a,int):return a%p
  return int(a.numerator)*pow(int(a.denominator),-1,p)%p
 try:
  M=U([cv(R.get((i,0),0)) for i in range(122)])
  if M.degree()!=121:continue
  coeff=[[cv(X.get((i,j),0)) for i in range(max(e[0]for e in X)+1)] for j in (0,1)]
  F={i:{e:cv(a) for e,a in V.items()} for i,V in H.items()}
 except ValueError:continue
 for mod,m in M.monic().factor()[1]:
  if m!=1:continue
  E=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD'); B=fq_default_poly_ctx(E)
  def rr(P):return E([int(a) for a in U(P)%mod])
  z=rr([0,1]);u=rr(coeff[1]);v=rr(coeff[0])
  if not u:continue
  q=-v/u
  zP=[z**i for i in range(130)];qP=[q**i for i in range(16)]
  def ev(V):
   A=[E(0)]*3
   for e,a in V.items():
    if a:A[e[1]]=A[e[1]]+E(a)*zP[e[0]]*qP[e[2]]
   return B(A)
  G={k:ev(v) for k,v in F.items()}
  if not all(G[k].degree()==d[k] for k in d):continue
  h=G[19].gcd(G[18]).gcd(G['s0'])
  print('degree preserving witness prime/subfield and tangent gcd',p,mod.degree(),h.degree(),flush=True)
  if h.degree()==0:raise SystemExit
  if h.degree()!=1:continue
  lam=-h[0]/h[1]
  jden=sum((E(cv(a))*zP[e[0]] for e,a in JA.items()),E(0))
  jnum=sum((E(cv(a))*zP[e[0]] for e,a in JB.items()),E(0))
  bd=18*(z*z-z+4)
  if not (jden and bd):continue
  j=-jnum/jden
  b=(z**5-11*z**4+10*z**3-26*z*z+4*z-2)/bd
  r=(1-z*z)/3
  H15=HH[15];BP=[b**i for i in range(max(e[0] for e in H15)+1)]
  RP=[r**i for i in range(max(e[1] for e in H15)+1)]
  JP=[j**i for i in range(max(e[2] for e in H15)+1)]
  QP=[q**i for i in range(max(e[4] for e in H15)+1)]
  value=E(0)
  for e,c in H15.items():
   m,rp,n,_,k,_,_=e
   for a in range(4):
    h=3-a
    if a<=m and h<=n:
     value+=E(cv(c)*comb(m,a)*comb(n,h))*BP[m-a]*RP[rp]*JP[n-h]*QP[k]*lam**h
  print('degree-3 high15 coefficient at forced normal ratio',not not value,flush=True)
  if value:raise SystemExit
print('No cubic obstruction witness in scout primes',flush=True)
