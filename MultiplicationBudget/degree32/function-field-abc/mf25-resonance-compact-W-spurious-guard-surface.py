"""Exact containment test for the observed s0=s1=0 formal component."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
names,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J0','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):a for e,a in P.items()})
W,A,B=map(rd,(W,s0,s1))
assert B%W==0
B=B//W
def c(P,n):
 return K.from_dict({e[:3]+(0,):a for e,a in P.to_dict().items() if e[3]==n})
a,b=c(A,1),c(A,0)
def ev(F):
 d=F.degrees()[3]
 return sum((c(F,j)*(-b)**j*a**(d-j) for j in range(d+1)),K.constant(0))
C=ev(B)
print('guard-surface elimination factors',[(q.degrees(),m) for q,m in C.factor()[1]],flush=True)
X={j:ev(rd(rows[j])) for j in (19,18,15)}
out=[]
for q,m in C.factor()[1]:
 contained=[j for j,f in X.items() if not f%q]
 print('guard factor',q.degrees(),m,'high rows vanish exactly',contained,flush=True)
 out.append((q.to_dict(),m,contained))
dump((a.to_dict(),b.to_dict(),out),open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','wb'))
