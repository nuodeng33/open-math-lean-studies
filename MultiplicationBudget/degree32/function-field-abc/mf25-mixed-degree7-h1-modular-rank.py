"""Prove absence on H1=0 via a degree-stable good reduction of the original rows."""
from pickle import load
from pathlib import Path
from flint import fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
rs=load((root/'mf25-mixed-degree7-regular-crt-61.pkl').open('rb'))+load((root/'mf25-mixed-degree7-crt-fibers.pkl').open('rb'))
for fr,hh,_,_,_ in rs:
 dr=len(fr)-1
 if dr not in (61,63):continue
 ntry=0;found=False
 for p in (65537,65539,65543):
  U=fmpz_mod_poly_ctx(p)
  def cv(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
  try:fm=U([cv(z) for z in fr])
  except ValueError:continue
  if fm.degree()!=dr:continue
  for f,m in fm.factor()[1]:
   F=fq_default_ctx(modulus=f.monic(),fq_type='FQ_NMOD')
   Qx=fq_default_poly_ctx(F)
   aa=F([int(z) for z in U([0,1])%f]);bb=F([int(z) for z in U([cv(-z) for z in hh[0]])%f])
   rr=[aa**j for j in range(70)];B=[bb**j for j in range(40)]
   def ev(h):
    v={}
    for (i,j,k,t,l),a in h.to_dict().items():
     assert not t
     key=int(k),int(l);v[key]=v.get(key,F.zero())+F(cv(a))*rr[int(j)]*B[int(i)]
    return {k:v0 for k,v0 in v.items() if not v0.is_zero()}
   if not ev(guard):continue
   h,k=ev(H),ev(K)
   E={n:ev(g) for n,g in G.items() if n!=23}
   if h.get((0,0)):
    assert not h.get((1,0)) and not k.get((1,0))
    ll=-k.get((0,0),F.zero())/h[0,0]
    Z=[Qx([v.get((j,0),F.zero())+ll*v.get((j,1),F.zero()) for j in range(7)]) for v in E.values()]
    bd=[max(g.degrees()[2],0) for n,g in G.items() if n!=23]
    X=Z[0]
    for y in Z[1:]:X=X.gcd(y)
    stable=any(y.degree()==d for y,d in zip(Z,bd))
    verdict=X.degree()==0 and stable
    ntry+=1
    print(dr,p,f.degree(),'H0 pivot',X.degree(),stable,flush=True)
    if verdict:found=True;break
  if found:break
 print('EXCLUDED' if found else 'unresolved by this certificate',dr,ntry,flush=True)
