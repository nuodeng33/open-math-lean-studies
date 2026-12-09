"""Project q after the two exact affine eliminations (normal t pivot chart)."""
from pathlib import Path
from pickle import load,dump
from itertools import combinations
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
w=Path('/tmp')
g,fs,A,C=load((w/'mf25-supra-mixed-pone-finite-project.pkl').open('rb'))
B=fmpq_mpoly_ctx.get(('b','r','q','t','F'))
R=fmpq_mpoly_ctx.get(('b','r'))
def cv(x):
 assert all(not any(k[2:]) for k in x)
 return R.from_dict({tuple(map(int,k[:2])):v for k,v in x.items()})
def sat(f,w):
 if not f:return f
 while (h:=f.gcd(w)).total_degree()>0:f=f//h
 return f
G=cv(g)
raw={i:B.from_dict(f) for i,f in fs.items()}
fs={}
for I,J in [(18,19),(18,15),(19,15)]:
 a,b=raw[I],raw[J]
 out= cv(a.resultant(b,'q').to_dict())
 raw_degree=out.degrees()
 out=sat(out,G)
 print((I,J),'q projection b,r degrees raw/guarded',raw_degree,out.degrees(),flush=True)
 fs[I,J]=out
for i,j in combinations(fs,2):
 print(i,j,'pairwise gcd degrees',fs[i].gcd(fs[j]).degrees(),flush=True)
dump({k:f.to_dict() for k,f in fs.items()},(w/'mf25-supra-mixed-pone-finite-qprojection.pkl').open('wb'))
