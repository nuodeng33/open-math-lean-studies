"""Homogeneous low-row rank tests when the half-difference has a pole.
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
G1=[cv(h9.numer),*(cv(x.numer) for x in minors([1,2,4]) if x)]
G2=[cv(x.numer) for x in minors([2,4]) if x]
if pzero:
 assert not (unt(cv(h9.numer),0).gcd(unt(cv(h5.numer),0))).degree()
 H=G1[0]
 for a in G1[1:]: H=H.gcd(a)
 print('p=0 h=a=u=0 guard-saturated gcd:',sat(H,w),flush=True)
 assert sat(H,w).total_degree()==0
 # R6 gives -3 i with i nonzero, independent of the free class-three slot.
 assert cols[2][0]==-3
 print('p=0 h!=0 a=l=u=0 impossible from R6 = -3i',flush=True)
else:
 # On h!=0, a=l=u=0 implies i!=0, and R6 is -i times
 # 1 - 6r + 4b +3r^2. Eliminate b exactly before other constraints.
 assert cols[2][0]==-(1-6*r+4*b+3*r*r)
 B=fmpq_poly([fmpq(-1,4),fmpq(3,2),fmpq(-3,4)])
 x=fmpq_poly([0,1])
 def trans(F):
  out=fmpq_poly()
  for (i,j),c in F.to_dict().items():out+=c*B**int(i)*x**int(j)
  return out
 v=trans(w*cv(h9.numer))
 if not v:
  print('p=1 h!=0 entire R6 graph fails original guard',flush=True)
 else:
  H=fmpq_poly()
  for g in G2:
   H=H.gcd(trans(g))
  print('p=1 h!=0 rank projection initial:',H,flush=True)
  while (g:=H.gcd(v)).degree()>0:H=H//g
  print('p=1 h!=0 rank projection guard-saturated:',H,flush=True)
 h=G1[0]
 H=fmpq_poly()
 for q in G1[1:]:
  A=sat(q,w)
  Z=h.resultant(A,'b')
  if Z:H=H.gcd(unt(Z,1))
 print('p=1 h=a=u=0 initial exact r factorization:',H.factor(),flush=True)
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
