"""Critical t pole with no low-matrix inverse, using the exact high15+23 slope."""
from pathlib import Path
from itertools import combinations,permutations
from pickle import dump
from flint import ctx,fmpq_mpoly_ctx,fmpq
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
assert not pzero
R=(x**27).rem(d)
Fcol=[K.zero,K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
h,k=h9,h5
A=[]
for row,f in zip(m,Fcol):
 a,l,i,u,v= row[:5]
 A.append([a-2*l-2*h*u,i,v,u/3+f,row[5]+l*h**2])
A.append([-30*h,K.zero,K(3),-K.one,5*h**3])
B=fmpq_mpoly_ctx.get(('b','r'))
def cv(f):return B.from_dict({tuple(map(int,k)):fmpq(int(c.numerator),int(c.denominator)) for k,c in f.items()})
guard=cv(detW.numer)
def sat(f):
 while f and (u:=f.gcd(guard)).total_degree()>0:f=f//u
 return f
pol=[sat(cv((2*h+k).numer))]
for ind in combinations(range(6),5):
 d0=K.zero
 for perm in permutations(range(5)):
  z=K.one
  for i,j in enumerate(perm):z*=A[ind[i]][j]
  d0+=(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(5),2))*z
 if d0:pol.append(sat(cv(d0.numer)))
print('necessary bidegrees',[f.degrees() for f in pol],flush=True)
P=None
A=pol[0]
for b in pol[1:]:
 z=sat(A.resultant(b,'b'))
 if not z:continue
 P=z if P is None else P.gcd(z)
 print('r cumulative',P.degrees(),flush=True)
 if P.total_degree()==0:break
assert P
print('exact necessary r factors',[(f.degrees(),m,str(f) if f.total_degree()<10 else None) for f,m in P.factor()[1]],flush=True)
dump(([f.to_dict() for f in pol],guard.to_dict(),P.to_dict()),open('/tmp/mf25-critical-t-pole-prefix.pkl','wb'))
