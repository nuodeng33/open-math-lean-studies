"""g18-loss degeneracies: q identically free, or all remaining g slopes vanish."""
from pathlib import Path
from pickle import dump
from itertools import combinations
s=Path(__file__).with_name('mf25-resonance-active-low-singular-project.py').read_text()
exec(s[:s.index('print(')])
GG=guard*t1
def pair(x,y):return c(x,'g',1)*c(y,'g',0)-c(x,'g',0)*c(y,'g',1)
H=[c(Z[18],'g',i) for i in (1,0)]
C=[pair(Z[i],Z[j]) for i,j in combinations((23,19,15),2)]
base=[sat(x,GG) for x in H+C if x]
coef_list=[]
for X in base:
 for e in range(X.degrees()[4]+1):
  x=sat(c(X,'q',e),GG)
  if x:coef_list.append(x)
coef_list.sort(key=lambda x:x.total_degree())
b=coef_list[0]
for x in coef_list[1:]:b=b.gcd(x)
print('q completely free: coefficient sizes',[(x.degrees(),len(x.to_dict())) for x in coef_list[:7]],'common curve',b.degrees(),flush=True)
P=[sat(c(Z[i],'g',j),GG) for i in (18,23,19,15) for j in (0,1)]
print('all g slopes/intercepts zero: exact row degrees',[(x.degrees(),len(x.to_dict())) for x in P if x],flush=True)
dump((names,GG.to_dict(),[x.to_dict() for x in coef_list],[x.to_dict() for x in P if x]),open('/tmp/mf25-resonance-active-low-singular-g-loss-strata.pkl','wb'))
