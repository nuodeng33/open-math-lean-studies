"""Exact odd closed points for finite normal chart: guard root + degree cap."""
from pathlib import Path
from pickle import load
from flint import fmpq_poly,fmpq,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
from sys import set_int_max_str_digits
ctx.threads=1;set_int_max_str_digits(50000)
w=Path('/tmp');root=w/'mf25-strong-even-crt'
pol=load((w/'mf25-strong-even-qt-normal-polys.pkl').open('rb'))
W,P,_=load((w/'mf25-p1-guards.pkl').open('rb'))
U,V,T,J=load((w/'mf25-strong-even-qt-exceptional-polys.pkl').open('rb'))
poly=fmpq_poly;zero,one=poly([]),poly([1])
def monic(f):return f//poly([f.leading_coefficient()])
def trim(a):
 while a and not a[-1]:a.pop()
 return a
s=Path(__file__).with_name('mf25-dynamic-fiber-gcd.py').read_text()
exec(s[s.index('class Split'):s.index('pieces=[];full=[]')])
def cv(d):
 c=[{} for _ in range(int(max(i for i,j in d))+1)]
 for (i,j),a in d.items():c[int(i)][int(j)]=fmpq(int(a.numerator),int(a.denominator))
 return [poly([z.get(j,0) for j in range(max(z,default=-1)+1)]) for z in c]
F=list(map(cv,pol))
G=list(map(cv,[W,P,U,T]))
Cache=load((root/'r-complete-factor.pkl').open('rb'))
for qs,m in Cache:
 deg=len(qs)-1
 if deg!=3 and "--cubic-only" in __import__("sys").argv:continue
 if deg%2==0:continue
 e=E(monic(poly(qs)))
 if deg==3:
  z=[]
  for f in F:z=e.gcd(z,e.bp(f))
  print('cubic exact b gcd before guard',len(z)-1,flush=True)
  for g in G:
   z=e.saturate(z,e.bp(g))
  print('cubic exact b gcd after guard',len(z)-1,flush=True)
  assert len(z)==1
  continue
 z=e.gcd(e.bp(G[2]),e.bp(G[3] if deg==23 else cv(V)))
 print(deg,'exact simultaneous guard b gcd degree',len(z)-1,flush=True)
 assert len(z)==2
 n=0
 p=65539 if deg==23 else 65537
 Q=nmod_poly([x%p for x in qs],p)
 assert Q.degree()==deg and Q.gcd(Q.derivative()).degree()==0
 for q,k in Q.factor()[1]:
  if q.degree()!=1:continue
  r0=int(-q[0])%p
  def ev(f):
   return nmod_poly([sum(int(x.numerator)*pow(int(x.denominator),-1,p)*pow(r0,j,p) for j,x in enumerate(a.coeffs()))%p for a in f],p)
  Jf=list(map(ev,F))
  if not any(a.degree()==len(f)-1 for a,f in zip(Jf,F)):continue
  g=Jf[0].gcd(Jf[1]).gcd(Jf[2]); n=g.degree()
  print(deg,'good prime gcd upper bound',p,r0,n,flush=True)
  break
 assert n>0
 for f in F:
  rem=e.bp(f)
  for k in range(n):rem=e.quo(rem,z)
 print(deg,'exact guard root multiplicity at least',n,'in all projections',flush=True)
