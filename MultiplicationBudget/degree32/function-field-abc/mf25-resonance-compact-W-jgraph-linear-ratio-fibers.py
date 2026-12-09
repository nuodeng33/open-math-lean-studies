"""Exact denominator-cleared q fibers; avoid expanding a degree-121 field inverse."""
from pickle import load,dump
from flint import fmpq_poly,fmpq_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
from sympy import nextprime
ctx.threads=1
W=fmpq_mpoly_ctx.get(('z','q'))
C0,lc,data=load(open('/tmp/mf25-resonance-compact-W-jgraph-leading-pseudorem.pkl','rb'))
def rows(F):
 D={}
 for (i,j),v in F.items():D.setdefault(j,{})[i]=v
 return [fmpq_poly([D.get(j,{}).get(i,0) for i in range(max(D.get(j,{}),default=0)+1)]) for j in range(max(D)+1)]
C=rows(C0);out=[]
for name,(xd,vd) in data.items():
 X=rows(xd)
 for h,m in W.from_dict(vd).factor()[1]:
  deg=h.degrees()[0]
  if deg%2==0: continue
  R=rows(h.to_dict())[0]
  c,b,a=[p%R for p in C]; assert a
  v,u=[p%R for p in (X+[fmpq_poly()])[:2]]
  if u:
   # q = -v/u. The resultant certificate is checked with no algebraic field inverse.
   ok=not ((a*v*v-b*v*u+c*u*u)%R)
   print(name,'z degree',deg,'linear q exact substitution valid',ok,flush=True)
   if ok:out.append((name,list(R),list(u),list(v)))
  elif v:
   print(name,'z degree',deg,'q-free constant contradiction',flush=True)
  else:
   test=None;p=65521
   for _ in range(25):
    p=int(nextprime(p));U=fmpz_mod_poly_ctx(p)
    def mr(x):return U([int(v.numerator)*pow(int(v.denominator),-1,p)%p for v in x])
    try:f0=mr(R);V=list(map(mr,[c,b,a]))
    except ValueError:continue
    if f0.degree()!=deg:continue
    for f,m0 in f0.monic().factor()[1]:
     if m0!=1:continue
     S=fq_default_ctx(modulus=f,fq_type='FQ_NMOD');B0=fq_default_poly_ctx(S)
     F=B0([S([int(x) for x in y%f]) for y in V])
     if F.degree()==2 and F.is_irreducible():test=(p,f.degree());break
    if test:break
   print(name,'z degree',deg,'quadratic q fiber irreducibility witness',test,flush=True)
   if test is None:out.append((name,list(R),None,[list(c),list(b),list(a)]))
  dump(out,open('/tmp/mf25-resonance-compact-W-jgraph-linear-ratio-fibers.pkl','wb'))
