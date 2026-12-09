"""Eliminate original high t,q at the old low-pivot-zero, new-low-unit chart."""
from pickle import load,dump
from pathlib import Path
from flint import ctx
ctx.threads=1
root=Path('/tmp')
old,new,W0,data=load((root/'mf25-critical-bounded-new6-high.pkl').open('rb'))
head=Path(__file__).with_name('mf25-critical-pone-finite-project.py').read_text()
defs=head[head.index('B=fmpq_mpoly_ctx'):head.index('pivot=c(F[17]')].replace('guard=cv(W)*cv(P)','guard=cv(W0)*cv(new)')
from flint import fmpq_mpoly_ctx,fmpq
exec(defs)
s=head[head.index('pivot=c(F[17]'):head.index('H,K=')].replace('<=1 for f','==0 for f')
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
dump((P.to_dict(),guard.to_dict(),B0,R.to_dict()),(root/'mf25-critical-bounded-new6-project.pkl').open('wb'))
