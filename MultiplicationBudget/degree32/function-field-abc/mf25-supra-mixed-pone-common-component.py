"""Diagnose the common component before attempting another large resultant."""
from pathlib import Path
from pickle import load,dump
from functools import reduce
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
w=Path('/tmp')
R=fmpq_mpoly_ctx.get(('b','r')); Q=fmpq_mpoly_ctx.get(('b','r','q','t','F'))
G,rows,U,V=load((w/'mf25-supra-mixed-pone-finite-project.pkl').open('rb'))
res=load((w/'mf25-supra-mixed-pone-finite-qprojection.pkl').open('rb'))
def base(d):
 assert all(not any(k[2:]) for k in d)
 return R.from_dict({tuple(map(int,k[:2])):x for k,x in d.items()})
fac=reduce(lambda x,y:x.gcd(y),[R.from_dict(c) for c in res.values()])
def leading(f,b):
 v=f.degrees()[b];return base({k[:b]+(0,)+k[b+1:]:x for k,x in f.to_dict().items() if k[b]==v})
u,v=Q.from_dict(U),Q.from_dict(V)
result=base(u.resultant(v,'q').to_dict())
print('common b,r factorization',[(g.degrees(),m) for g,m in fac.factor()[1]],flush=True)
print('intersection with simultaneous E23-free-coefficient and intercept', fac.gcd(result).degrees(),flush=True)
print('common component leading q coefficient supports',[(i,fac.gcd(leading(Q.from_dict(f),2)).degrees()) for i,f in rows.items()],flush=True)
print('common factor exact polynomial:',fac,flush=True)
dump((fac.to_dict(), result.to_dict()),(w/'mf25-supra-mixed-pone-common-component.pkl').open('wb'))
