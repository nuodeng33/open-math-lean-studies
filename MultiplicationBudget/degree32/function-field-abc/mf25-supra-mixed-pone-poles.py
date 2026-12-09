"""Weak j^2, frozen27 and even perturbations share the mixed leading layer."""
from pathlib import Path
from functools import reduce
from itertools import combinations,permutations
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
assert not pzero
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,ctx
from pickle import dump
ctx.threads=1
RR=fmpq_mpoly_ctx.get(("b","r"))
H,J=h9,h5
R27=(x**27).rem(d)
f=[K.zero,coef(R27,11),coef(R27,7),coef(R27,3)-C8]
M=[m[i][:5]+[-z] for i,z in zip((0,2,3,4),f)]
def cokey(M,c):
 A=[[row[j] for j in c] for row in M];n=len(c);F=[]
 for I in combinations(range(len(A)),n):
  z=K.zero
  for P in permutations(range(n)):
   q=K.one
   for i,j in enumerate(P):q*=A[I[i]][j]
   z+=(-1)**sum(P[i]>P[j] for i,j in combinations(range(n),2))*q
  if z:F.append(z.numer)
 return F
def proj(label,fixed,extra=None,shift_u=False):
 B=[row[:] for row in M]
 if shift_u:
  for row in B:row[0]-=2*H*row[3]+2*row[1]
 openi=[i for i in range(5) if i not in fixed]
 for row in B:row[5]-=sum((row[j]*v for j,v in fixed.items()),K.zero)
 p=cokey(B,openi+[5])
 if extra is not None:p.append(extra.numer)
 def cv(f):return RR.from_dict({k:fmpq(int(c.numerator),int(c.denominator)) for k,c in f.items()})
 w=cv(detW.numer)
 if label=='q-tau-nonzero':w*=cv(H.numer)
 def sat(f):
  if not f:return f
  while (d:=f.gcd(w)).total_degree()>0:f=f//d
  return f
 pol=[sat(cv(f)) for f in p if f]
 if any(f.total_degree()==0 for f in pol):
  print(label,'excluded by constant guarded equation',flush=True);return
 print(label,'necessary b,r degrees',[x.degrees() for x in pol],flush=True)
 q=fmpq_poly()
 for x,y in combinations(sorted(pol,key=lambda x:x.total_degree()),2):
  z=x.resultant(y,'b')
  if not z:continue
  v=[0]*(int(z.degrees()[1])+1)
  for (i,j),c in z.to_dict().items():
   assert i==0;v[int(j)]=c
  q=q.gcd(fmpq_poly(v))
  if q.degree()==0:break
 assert q
 F=q.factor()[1]
 print(label,'exact irreducible projected degrees',[(r.degree(),m) for r,m in F],flush=True)
 dump(([r.to_dict() for r in pol],w.to_dict(),[(list(map(str,r.coeffs())),m) for r,m in F]),
      open('/tmp/mf25-supra-mixed-pone-'+label+'.pkl','wb'))
proj('q-tau-zero',{0:K.zero,3:K(2)/5},H)
aa=-1/(120*H)
proj('q-tau-nonzero',{0:aa,1:aa*J/H,3:K(7)/20})
proj('t-pole',{1:K.zero,3:K(1)/3},J+2*H,shift_u=True)
