"""Four homogeneous low equations, cofactors without inverting P."""
from pathlib import Path
from itertools import permutations
from functools import reduce
from flint import fmpq_mpoly_ctx,fmpq,ctx
from pickle import dump
from sympy.polys.rings import ring
ctx.threads=1
p=Path(__file__).with_name('mf25-strong-even-high-residual.py')
s=p.read_text()
exec(s[s.index('src=Path'):s.index("cross='--cross-p0'")])
A0=[m[i][:5] for i in (0,2,3,4)]
def cof(j):
 I=[i for i in range(5) if i!=j]
 F=K.zero
 for P in permutations(range(4)):
  x=K.one
  for k,l in enumerate(P):x*=A0[k][I[l]]
  F+=(-1)**(j+sum(P[k]>P[l] for k in range(4) for l in range(k+1,4)))*x
 return F
vs=list(map(cof,range(5)))
assert any(vs)
assert all(not sum((x*y for x,y in zip(row,vs)),K.zero) for row in A0)
den=reduce(lambda a,b:a.lcm(b),(x.denom for x in vs))
num=[den.exquo(x.denom)*x.numer for x in vs]
common=reduce(lambda a,b:a.gcd(b),num)
g=common
while max(map(sum,g),default=0)>0:
 h=g.gcd(detW.numer)
 assert max(map(sum,h),default=0)>0,('common support outside W',g)
 g=g.exquo(h)
for row in A0:
 for v0 in row:
  g=v0.denom
  while max(map(sum,g),default=0)>0:
   h=g.gcd(detW.numer)
   assert max(map(sum,h),default=0)>0
   g=g.exquo(h)
a,l,i,u,v=(K(x.exquo(common)) for x in num)
print('cofactor column degrees',[(x.numer.degree(0),x.numer.degree(1)) for x in (a,l,i,u,v)],flush=True)
dump([dict(x.numer) for x in (a,l,i,u,v)],open('/tmp/mf25-strong-even-pone-cofactors.pkl','wb'))
exec(s[s.index('T,q,t=ring'):s.index("with open('/tmp/mf25-strong-even-rows-")])
dump(rows,open('/tmp/mf25-strong-even-rows-p1-cross.pkl','wb'))
