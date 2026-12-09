"""Exact necessary supports for the high t and free-a rank losses."""
from pathlib import Path
from pickle import dump
s=Path(__file__).with_name('mf25-resonance-active-low-singular-project.py').read_text()
exec(s[:s.index('print(')])
from itertools import combinations
def pair(x,y,key):return c(x,key,1)*c(y,key,0)-c(x,key,0)*c(y,key,1)
base=guard
def reports(label,rows,g,norm_rows=()):
 forms=[]
 for a,b in combinations(rows,2):
  R0=a.resultant(b,'q')
  if R0:forms.append(sat(R0,g))
 forms+=list(norm_rows)
 F=None
 for y in forms:
  if not y:continue
  F=y if F is None else F.gcd(y)
  print(label,'q norm',y.degrees(),F.degrees(),flush=True)
  if F.total_degree()==0:break
 assert F is not None
 print(label,'projected curves',[(f.degrees(),m) for f,m in F.factor()[1]],flush=True)
 dump((names,g.to_dict(),[y.to_dict() for y in forms],F.to_dict()),open(f'/tmp/mf25-resonance-active-low-singular-{label}.pkl','wb'))
reports('t-loss',[sat(t0,base),sat(pair(R[23],R[19],'g'),base)],base,[sat(t1,base)])
row18=[sat(c(Z[18],'g',i),base*t1) for i in (0,1)]
compat=[sat(pair(Z[i],Z[j],'g'),base*t1) for i,j in combinations((23,19,15),2)]
reports('g-loss',[x for x in row18+compat if x],base*t1)
