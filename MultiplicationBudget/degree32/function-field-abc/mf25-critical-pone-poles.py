"""Critical Y27 forcing, p=1 regular low matrix, exact q/t pole projections."""
from pathlib import Path
from itertools import combinations
from pickle import load,dump
from flint import ctx,fmpq_mpoly_ctx,fmpq,fmpq_poly
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
w=Path('/tmp')
AA,PD=load((w/'mf25-cubic-frozen-critical-low-p1.pkl').open('rb'))
def re(x):return K(K.ring.from_dict(x[0]))/K(K.ring.from_dict(x[1]))
(a0,a1),(l0,l1),(i0,i1),(u0,u1),(v0,v1)=[tuple(map(re,v)) for v in AA]
h,k=h9,h5
R=fmpq_mpoly_ctx.get(('b','r'))
def cv(f):return R.from_dict({tuple(map(int,s)):fmpq(int(x.numerator),int(x.denominator)) for s,x in f.items()})
def sat(f,w):
 if not f:return f
 while (g:=f.gcd(w)).total_degree()>0:f=f//g
 return f
guard=cv(detW.numer)*cv(PD[0])
def proj(name,pairs,other=[],extra=R.constant(1)):
 rows=[sat(cv((a*d-b*c).numer),guard*extra) for (a,b),(c,d) in combinations(pairs,2) if a*d!=b*c]
 rows.extend(sat(cv(f.numer),guard*extra) for f in other)
 rows.sort(key=lambda f:f.total_degree())
 dump((guard.to_dict(),[x.to_dict() for x in rows]),(w/f'mf25-critical-pone-{name}.pkl').open('wb'))
 print(name,'guarded bidegrees',[x.degrees() for x in rows],flush=True)
 if any(f.total_degree()==0 for f in rows):print(name,'constant necessary equation',flush=True);return
 G=fmpq_poly()
 for a,b in combinations(rows,2):
  g=a.resultant(b,'b')
  if not g:continue
  z=[0]*(int(g.degrees()[1])+1)
  for (i,j),v in g.to_dict().items():
   assert i==0;z[int(j)]=v
  G=G.gcd(fmpq_poly(z))
  print(name,'running projected r degree',G.degree(),flush=True)
  if G.degree()==0:break
 print(name,'exact r factors',[(f.degree(),m) for f,m in G.factor()[1]],flush=True)
 dump([(list(map(str,f.coeffs())),m) for f,m in G.factor()[1]],(w/f'mf25-critical-pone-{name}-r.pkl').open('wb'))
proj('q-tauzero',[(a0,a1),(u0,u1-K(2)/5)],[h])
proj('q-taunonzero',[(120*a0*h,120*a1*h+1),(u0-6*a0*h,u1-6*a1*h-K(2)/5),(h*(h*h+l0)-a0*k,h*l1-a1*k)],extra=cv(h.numer))
proj('t-pole',[(2*a0+h*h+l0,2*a1+l1),(6*a0*h+3*u0,6*a1*h+3*u1-1)],[2*h+k])
