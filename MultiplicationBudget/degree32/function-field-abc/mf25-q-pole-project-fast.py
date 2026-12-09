"""Exact low obstruction: denominators only supported on W; remove
guard-supported polynomial factors before pairwise projections."""
from pathlib import Path
from itertools import combinations, permutations
from flint import fmpq_mpoly_ctx, fmpq_poly, fmpq, ctx, nmod_poly
from sys import argv
ctx.threads=1
src=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(src[:src.index('from sympy import groebner')])
A=fmpq_mpoly_ctx.get(('b','r'))
def transfer(P):
 return A.from_dict({k+(0,)*(2-len(k)):fmpq(int(x.numerator),int(x.denominator)) for k,x in P.items()})
def univar(F, idx):
 co=F.to_dict()
 assert all(k[1-idx]==0 for k in co)
 c=[fmpq(0)]*(F.degrees()[idx]+1)
 for k,x in co.items(): c[k[idx]]=x
 return fmpq_poly(c)
def reduceguard(F,W):
 if not F:return F
 while (g:=F.gcd(W)).total_degree()>0:F=F//g
 return F
def project(label,nums,guard):
 W=transfer(guard.numer)
 F=[reduceguard(transfer(f.numer),W) for f in nums if f]
 if any(f.total_degree()==0 for f in F):
  print(label, 'excluded by constant guard-saturated equation', flush=True);return
 if pzero:
  G=F[0]
  for f in F[1:]: G=G.gcd(f)
  print(label,'exact saturated univariate gcd:',str(G),flush=True);return
 # Use the retained multivariate objects, ordered by degree.
 F=sorted({str(f):f for f in F}.values(),key=lambda f:(f.total_degree(),len(f.to_dict())))
 print(label,'guard-saturated input degrees:',[f.degrees() for f in F],flush=True)
 # Pairwise exact resultants give a necessary one-variable projection;
 # reduction by W or h here is *not* done on the projection.
 G=None
 for x,y in combinations(F,2):
  if x.degrees()[0]==y.degrees()[0]==0:
   T=univar(x,1).gcd(univar(y,1))
  else: T=univar(x.resultant(y,'b'),1)
  if not T:continue
  G=T if G is None else G.gcd(T)
  if G.degree()<=0:break
 assert G is not None
 print(label,'projection eliminates b','degree',G.degree(),'factorization',str(G.factor()),flush=True)
 if G.degree()==0:return
 F3=fmpq_poly([-4,9,-6,3]); F6=fmpq_poly([7,-36,78,-104,95,-48,12])
 assert not (G%(F3*F6)) and G.degree()==54 and not (G%(F3*F6)**6)
 for f in [F3,F6]:
  mod=nmod_poly([int(c) for c in f.coeffs()],13)
  assert mod.degree()==f.degree() and [g.degree() for g,m in mod.factor()[1] if m==1]==[f.degree()]
 # Exact guarded fiber over the cubic closed point, no numerical embedding.
 from sympy import Poly, symbols
 rr=symbols('r')
 E=QQ.alg_field_from_poly(Poly(3*rr**3-6*rr*rr+9*rr-4,rr,domain=QQ),alias='r0')
 BR,bb=ring('b',E)
 def fiber(f):
  c={}
  for (i,j),y in f.to_dict().items():
   i,j=int(i),int(j)
   c[i]=c.get(i,E.zero)+E.convert(QQ(int(y.numerator),int(y.denominator)))*E.unit**j
  return BR.from_dict({(i,):v for i,v in c.items() if v})
 L=[g for f in F if (g:=fiber(f))]
 assert L
 Hf=L[0]
 for f in L[1:]: Hf=Hf.gcd(f)
 dw=fiber(W)
 assert dw
 raw=Hf.degree()
 while (g:=Hf.gcd(dw)).degree()>0:Hf=Hf.exquo(g)
 print('cubic fiber gcd degree before/after W*h saturation:',raw,Hf.degree(),flush=True)
 assert Hf.degree()==0
def fixed_mins(fixed):
 M=[[row[j] for j in range(5) if j not in fixed]+[row[5]-sum(row[j]*x for j,x in fixed.items())] for row in m]
 n=len(M[0])
 for I in combinations(range(5),n):
  f=K.zero
  for J in permutations(range(n)):
   product=K.one
   for ii in range(n): product*=M[I[ii]][J[ii]]
   f+=(-1)**sum(J[j]<J[i] for i in range(n) for j in range(i+1,n))*product
  yield f
if pzero:
 project('h=k=0', [h9,h5],detW)
 project('h=a=u=0', [h9,*fixed_mins({0:K.zero,3:K.zero})],detW)
project('h!=0:a=u=0,l=-h^2', list(fixed_mins({0:K.zero,3:K.zero,1:-h9**2})),detW*h9)
