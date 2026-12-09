"""Exact supports where the original-prefix l pivot or the q23 pivot vanishes."""
from pickle import load,dump
from pathlib import Path
from flint import ctx,fmpq_mpoly_ctx
ctx.threads=1
root=Path('/tmp')
gd,pp0,pp1,rr,_=load((root/'mf25-critical-prefix-project-exact-rows.pkl').open('rb'))
B=fmpq_mpoly_ctx.get(('b','r'))
def cv(d,i=0):
 return B.from_dict({k[:2]:v for k,v in d.items() if k[2]==i and not any(k[3:])})
g,U0,U1=map(cv,(gd,pp0,pp1))
Q0,Q1=(cv(rr[23],i) for i in (0,1))
def sat(f,g):
 while f and (d:=f.gcd(g)).total_degree()>0:f=f//d
 return f
for tag,A,C,guard in [('Fzero',U0,U1,g),('qzero',Q0,Q1,g*U1)]:
 A=sat(A,guard); C=sat(C,guard); d=A.gcd(C)
 print(tag,'degrees',A.degrees(),C.degrees(),'common component',d.degrees(),flush=True)
 print(tag,'common factors',[(f.degrees(),m,str(f) if f.total_degree()<8 else None) for f,m in d.factor()[1]],flush=True)
 R=A.resultant(C,'b')
 if not R:continue
 print(tag,'projection',R.degrees(),'factors',[(f.degrees(),m,str(f) if f.total_degree()<10 else None) for f,m in R.factor()[1]],flush=True)
 dump((A.to_dict(),guard.to_dict(),{0:C.to_dict()},R.to_dict()),(root/f'mf25-critical-prefix-exceptional-{tag}.pkl').open('wb'))
