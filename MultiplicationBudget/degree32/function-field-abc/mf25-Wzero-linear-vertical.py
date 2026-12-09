"""Locate exceptional z points on the linear wrong-sign lift."""
from pathlib import Path
s=Path(__file__).with_name('mf25-Wzero-linear-curve-guards.py').read_text()
exec(s[:s.index('for X,m,F in Ls:')])
for X,m,F in Ls:
 for tag,(P,e) in enumerate(F):
  if max(g for z,g in P)!=1:continue
  def fg(i):
   z={e:a for (e,g),a in P.items() if g==i}
   return Q(fmpq_poly([z.get(j,0) for j in range(max(z,default=-1)+1)]))
  gg=-fg(0)/fg(1)
  GG={name:qeval(p,gg) for name,p in objects.items()}
  if any(not v for v in GG.values()):
   print(free,tag,'identically guard zero',[n for n,v in GG.items() if not v],flush=True);continue
  A=None
  for n in (19,18,15):
   for q,c0 in qeval(rows[n],gg).items():
    A=c0.n if A is None else A.gcd(c0.n)
  assert A
  print(free,tag,'raw q-free vertical z degree',A.degree(),flush=True)
  # A zero of the primitive linear leading coefficient has no finite g.
  c=fg(1).n
  def sat(a,b):
   while a and (g:=a.gcd(b)).degree()>0:a=a//g
   return a
  A=sat(A,c*fmpq_poly([4,-1,1]))
  for name,v in GG.items():
   C=None
   for qq,n in v.items():C=n.n if C is None else C.gcd(n.n)
   A=sat(A,C)
  print('remaining exact z factors',[(q.degree(),e,str(q) if q.degree()<8 else '') for q,e in A.factor()[1]],flush=True)
