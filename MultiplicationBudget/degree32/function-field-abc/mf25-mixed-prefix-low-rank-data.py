"""Direct low block with the true prefix, without choosing l as an inverse pivot."""
from pathlib import Path
from itertools import combinations,permutations
from pickle import dump
from flint import ctx,fmpq,fmpq_mpoly_ctx
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
assert not pzero
F=(x**27).rem(d)
direct=[row[:5]+[-z] for row,z in zip([m[k] for k in (0,2,3,4)],[K.zero,coef(F,11),coef(F,7),coef(F,3)-C8])]
direct.append([6*h9,K.zero,K.zero,K(3),K.zero,K.one])
def det(W):
 n=len(W)
 ans=K.zero
 for p in permutations(range(n)):
  z=K.one
  for i,j in enumerate(p):z*=W[i][j]
  ans+=(-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*z
 return ans
B=fmpq_mpoly_ctx.get(('b','r'))
def cv(v):return B.from_dict({tuple(map(int,k)):fmpq(int(a.numerator),int(a.denominator)) for k,a in v.items()})
base=cv(detW.numer)
def sat(f,g):
 while f and (w:=f.gcd(g)).total_degree()>0:f=f//w
 return f
orig=det([[row[i] for i in (0,2,3,4)] for row in direct[:4]])
new=det([row[:5] for row in direct])
a=sat(cv(orig.numer),base);b=sat(cv(new.numer),base)
print('original-l and prefix-completed minors',a.degrees(),b.degrees(),flush=True)
print('genuine common support',[(u.degrees(),m,str(u) if u.total_degree()<10 else None) for u,m in a.gcd(b).factor()[1]],flush=True)
C=[]
for k in range(5):
 A=[row[:] for row in direct]
 for row in A:row[k]=row[5]
 v=det([row[:5] for row in A])
 C.append(sat(cv(v.numer),base))
G=b
for c in C:G=G.gcd(c)
print('prefix-full rank-zero and consistency common curves',[(u.degrees(),m,str(u) if u.total_degree()<10 else None) for u,m in G.factor()[1]],flush=True)
dump((a.to_dict(),b.to_dict(),[c.to_dict() for c in C],base.to_dict()),open('/tmp/mf25-mixed-prefix-low-rank-data.pkl','wb'))
