"""Critical uncontrolled q,t: add the true prefix/late t-elimination row."""
from pathlib import Path
from functools import reduce
from itertools import combinations,permutations
from pickle import dump
from flint import ctx,fmpq_mpoly_ctx,fmpq,fmpq_poly
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
assert not pzero
R=(x**27).rem(d)
Fcol=[K.zero,K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
h,k=h9,h5
aa=-1/(120*h); ll=aa*k/h; uu=K(7)/20
A=[]
for row,f in zip(m,Fcol):
 a,l,i,u,v= row[:5]
 A.append([i,v,a*aa+l*ll+u*uu+f,row[5]+l*h**2])
A.append([K.zero,K(3),-18*aa*h+3*aa*k+3*h*ll-1-(2*h+k)/(5*h),5*h**3])
B=fmpq_mpoly_ctx.get(('b','r'))
def cv(f):return B.from_dict({tuple(map(int,k)):fmpq(int(c.numerator),int(c.denominator)) for k,c in f.items()})
guard=cv(detW.numer)*cv(h.numer)
def sat(f):
 while f and (u:=f.gcd(guard)).total_degree()>0:f=f//u
 return f
pol=[]
for ind in combinations(range(6),4):
 d0=K.zero
 for perm in permutations(range(4)):
  z=K.one
  for i,j in enumerate(perm):z*=A[ind[i]][j]
  d0+=(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(4),2))*z
 if d0:pol.append(sat(cv(d0.numer)))
print('augmented necessary rows due to true-prefix syzygy',[f.degrees() for f in pol],flush=True)
P=None
for a,b in combinations(sorted(pol,key=lambda x:x.total_degree()),2):
 z=sat(a.resultant(b,'b'))
 if not z:continue
 P=z if P is None else P.gcd(z)
 print('r cumulative',P.degrees(),flush=True)
 if P.total_degree()==0:break
assert P
print('exact necessary r factors',[(f.degrees(),m,str(f) if f.total_degree()<10 else None) for f,m in P.factor()[1]],flush=True)
dump(([f.to_dict() for f in pol],guard.to_dict(),P.to_dict()),open('/tmp/mf25-critical-q-pole-nonzero-prefix.pkl','wb'))
