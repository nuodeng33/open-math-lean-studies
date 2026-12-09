"""Eliminate original high t,q at the old low-pivot-zero, new-low-unit chart."""
from pickle import load,dump
from pathlib import Path
from flint import ctx
ctx.threads=1
root=Path('/tmp')
old,new,W0,data=load((root/'mf25-mixed-prefix-low-rank-regular-high.pkl').open('rb'))
head=Path(__file__).with_name('mf25-supra-mixed-pone-finite-project.py').read_text()
exec(head[head.index('from flint import '):head.index('_,low=')].replace("data=load((root/'mf25-supra-mixed-pone-finite-high.pkl').open('rb'))",""))
guard=cv(W0)*cv(new)
s=head[head.index('def row('):head.index('H,K=')].replace("assert all(f.degrees()[4]<=1 for f in G.values())","assert all(f.degrees()[4]==0 for f in G.values())")
exec(s)
P=lift(cv(old))
print('pivots',pivot.degrees(),[G[j].degrees() for j in G],flush=True)
R=None
from itertools import combinations
B0={}
for i,j in combinations(G,2):
 y=sat(G[i].resultant(G[j],'q'),guard)
 if not y:continue
 u=sat(P.resultant(y,'b'),guard)
 if not u:continue
 R=u if R is None else R.gcd(u)
 B0[i,j]=y.to_dict()
 print('r norm',i,j,u.degrees(),R.degrees(),flush=True)
 if R.total_degree()==0:break
assert R
print('r factor profile',[(v.degrees(),m,str(v) if v.total_degree()<10 else None) for v,m in R.factor()[1]],flush=True)
dump((P.to_dict(),guard.to_dict(),B0,R.to_dict()),(root/'mf25-mixed-prefix-low-rank-regular-project.pkl').open('wb'))
