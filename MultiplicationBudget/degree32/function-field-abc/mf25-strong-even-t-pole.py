"""Homogeneous low-row rank tests when t has a pole and q is finite.
All exact; ignores R10 entirely so the low-matrix determinant is unguarded."""
from itertools import combinations,permutations
from pathlib import Path
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,nmod_poly,ctx
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
R=fmpq_mpoly_ctx.get(('b','r'))
def cv(f):return R.from_dict({k+(0,)*(2-len(k)):fmpq(int(x.numerator),int(x.denominator)) for k,x in f.items()})
def unt(f,j):
 a=[fmpq(0)]*(f.degrees()[j]+1)
 for s,c in f.to_dict().items():
  assert s[1-j]==0
  a[int(s[j])]=c
 return fmpq_poly(a)
def sat(f,w):
 if f:
  while (g:=f.gcd(w)).total_degree()>0:f=f//g
 return f
def minors(cols):
 rr=[0,2,3,4]
 for ii in combinations(rr,len(cols)):
  d=K.zero
  for J in permutations(range(len(cols))):
   p=K.one
   for j,k in enumerate(J):p*=m[ii[j]][cols[k]]
   d+=(-1)**sum(J[j]>J[k] for j,k in combinations(range(len(J)),2))*p
  yield d
w=cv(detW.numer)
p=K(int(not pzero))
# l=-2ap, u=-2ah; unknown vector (a,i,v) is nonzero.
for row in m: row[0]=row[0]-2*p*row[1]-2*h9*row[3]
G1=[cv((h5+2*p*h9).numer),*(cv(x.numer) for x in minors([0,2,4]) if x)]
if pzero:
 H=G1[0]
 for a in G1[1:]: H=H.gcd(a)
 print('p=0 saturated gcd:',sat(H,w),flush=True)
 assert sat(H,w).total_degree()==0
else:
 h=G1[0]
 H=fmpq_poly()
 for q in G1[1:]:
  A=sat(q,w)
  Z=h.resultant(A,'b')
  if Z:H=H.gcd(unt(Z,1))
 print('p=1 t diverges initial exact r factorization:',H.factor(),flush=True)
 from sympy import Poly, symbols
 rr=symbols('r')
 for f,mul in H.factor()[1]:
  fs=Poly(sum(QQ(int(c.numerator),int(c.denominator))*rr**j for j,c in enumerate(f.coeffs())),rr,domain=QQ)
  E=QQ.alg_field_from_poly(fs,alias='r0')
  BR,bb=ring('b',E)
  def fiber(F):
   c={}
   for (i,j),y in F.to_dict().items():
    i,j=int(i),int(j)
    c[i]=c.get(i,E.zero)+E.convert(QQ(int(y.numerator),int(y.denominator)))*E.unit**j
   return BR.from_dict({(i,):v for i,v in c.items() if v})
  g=BR.zero
  for F in G1:
   g=g.gcd(fiber(F))
  w0=fiber(w)
  if not w0: print('fiber degree',f.degree(),'whole guard zero',flush=True);continue
  if not g:print('fiber degree',f.degree(),'unhandled full fiber',flush=True);continue
  a=g.degree()
  while (d0:=g.gcd(w0)).degree()>0:g=g.exquo(d0)
  print('fiber degree',f.degree(),'b gcd raw/guarded:',a,g.degree(),flush=True)
