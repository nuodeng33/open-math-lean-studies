"""Simultaneous t17 and fifth low-row pivot loss."""
from pathlib import Path
from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
root=Path('/tmp')
head=Path(__file__).with_name('mf25-supra-mixed-pone-finite-project.py').read_text()
exec(head[:head.index('pivot=c(F[17]')])
S0=c(F[17],3,1).to_dict()
_,P0,P1,_,_=load((root/'mf25-mixed-prefix-project-exact-rows.pkl').open('rb'))
W,L,_=load((root/'mf25-p1-guards.pkl').open('rb'))
_,low=load((root/'mf25-supra-mixed-pone-affine-1.pkl').open('rb'))
B=fmpq_mpoly_ctx.get(('b','r'))
def sp(d):return B.from_dict({k[:2]:fmpq(int(c.numerator),int(c.denominator)) for k,c in d.items()})
def sat(f,g):
 while f and (x:=f.gcd(g)).total_degree()>0:f=f//x
 return f
g=sp(W)*sp(low[0])
S,A,C=(sat(sp(v),g) for v in (S0,P0,P1))
K0=sat(S.resultant(sat(A,g),'b'),g);K1=sat(S.resultant(sat(C,g),'b'),g)
R=K0.gcd(K1)
print('double pivot loss r support',R.degrees(),[(v.degrees(),m,str(v) if v.total_degree()<10 else None) for v,m in R.factor()[1]],flush=True)
dump((S.to_dict(),g.to_dict(),{0:A.to_dict(),1:C.to_dict()},R.to_dict()),(root/'mf25-mixed-prefix-double-zero-high17.pkl').open('wb'))
