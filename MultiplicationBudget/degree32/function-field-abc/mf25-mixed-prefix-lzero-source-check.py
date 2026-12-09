"""Original q/l equations on the remaining odd-degree l-pivot-zero base point."""
from pickle import load
from flint import fmpz_mod_poly_ctx, fq_default_ctx,fq_default_poly_ctx
fr,hh,*_=load(open('/tmp/mf25-mixed-prefix-exceptional-crt-lzero-61.pkl','rb'))[0]
assert len(fr)==62 and len(hh)==2 and hh[1]==[1]
guard,rows,H0,K0=load(open('/tmp/mf25-supra-mixed-pone-finite-project.pkl','rb'))
for p in (65537,65539,65543):
 U=fmpz_mod_poly_ctx(p)
 def cv(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
 for f,e in U([cv(z) for z in fr]).factor()[1]:
  F=fq_default_ctx(modulus=f.monic(),fq_type='FQ_NMOD')
  B=fq_default_poly_ctx(F)
  aa=F([int(z) for z in U([0,1])%f]);bb=F([int(z) for z in U([cv(-z) for z in hh[0]])%f])
  pr=[aa**i for i in range(400)];pb=[bb**i for i in range(160)]
  def sp(D):
   V={}
   for (i,j,k,t,l),a in D.items():
    assert not(t or l)
    V[k]=V.get(k,F.zero())+F(cv(a))*pb[int(i)]*pr[int(j)]
   return B([V.get(i,F.zero()) for i in range(max(V)+1)])
  assert not sp(guard).is_zero()
  X=[sp(v) for v in rows.values()]
  stable=any(a.degree()==max(k[2] for k in b) for a,b in zip(X,rows.values()))
  Z=X[0].gcd(X[1]).gcd(X[2])
  h,k=sp(H0),sp(K0)
  print('655xx, r degree, source projection gcd, common high23 gcd, stable',p,f.degree(),Z.degree(),h.gcd(k).degree(),stable,flush=True)
  if stable and Z.degree()==0:
   print('EXCLUDED characteristic zero by unit rank',flush=True)
   raise SystemExit
