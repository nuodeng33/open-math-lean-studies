from pickle import load
from flint import fmpq_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,A,B,E,F,_,_,_=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
E,F=[K.from_dict({e[:2]:v for e,v in P.items()}) for P in (E,F)]
C=E.gcd(F)
assert [(g.degrees(),m) for g,m in C.factor()[1]]==[((8,17),1)]
rows2={k:{e[:3]+(e[4],):v for e,v in rows[k].items()} for k in (19,18,15)}
D0,A0,B0,W0=[{e[:2]:v for e,v in P.items()} for P in (C.to_dict(),A,B,W0)]
for p in (65537,65539):
 U=fmpz_mod_poly_ctx(p)
 def cv(v):return v%p if isinstance(v,int) else int(v.numerator)*pow(int(v.denominator),-1,p)%p
 R=[{e:cv(v) for e,v in P.items()} for P in (D0,A0,B0,W0,*rows2.values())]
 for n in range(2,24):
  c=[0]*9
  for (i,j),v in R[0].items():c[i]=(c[i]+v*pow(n,j,p))%p
  P=U(c)
  if P.degree()!=8:continue
  for pol,m in P.factor()[1]:
   if m!=1:continue
   S=fq_default_ctx(modulus=pol,fq_type='FQ_NMOD');L=fq_default_poly_ctx(S)
   x=S([int(v) for v in U([0,1])%pol]);r=S(n)
   def ev(P):return sum((S(v)*x**i*r**j for (i,j),v in P.items()),S(0))
   a,b,w=map(ev,R[1:4])
   if not a or not w:continue
   J=-b/a
   def asq(P):
    degree=max(e[3] for e in P);out=[S(0) for _ in range(degree+1)]
    for (i,j,k,l),v in P.items():out[l]+=S(v)*x**i*r**j*J**k
    return L(out),degree
   T=list(map(asq,R[4:])); g=T[0][0].gcd(T[1][0]).gcd(T[2][0])
   print('fiber',p,n,pol.degree(),[X.degree() for X,d in T],g.degree(), g if g.degree()<4 else '',flush=True)
   for (i,(X,a)),(j,(Y,b)) in combinations(enumerate(T),2):
    if (X.degree()==a or Y.degree()==b) and X and Y and X.gcd(Y).degree()==0:
     print('Resultant witness',p,n,pol,i,j,[a,b],flush=True);raise SystemExit
   if g.degree()==0 and any(X.degree()==a for X,a in T):
    print('Projective triple no-common witness:',p,n,pol,flush=True);raise SystemExit
