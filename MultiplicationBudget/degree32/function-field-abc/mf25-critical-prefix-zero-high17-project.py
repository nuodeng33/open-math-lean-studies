"""No high17 t pivot: use its intercept and pairwise affine t compatibility."""
from pathlib import Path
from pickle import load,dump
from flint import ctx,fmpq_mpoly_ctx
from itertools import combinations
ctx.threads=1
root=Path('/tmp')
old=Path(__file__).with_name('mf25-critical-pone-finite-project.py').read_text()
exec(old[:old.index('pivot=c(F[17]')])
orig=lift(guard)
gd,pp0,pp1,rr,_=load((root/'mf25-critical-prefix-project-exact-rows.pkl').open('rb'))
U0,U1=C.from_dict(pp0),C.from_dict(pp1)
g=orig*U1
S=sat(c(F[17],3,1),g)
assert list(S.degrees()[2:])==[0,0,0]
V={n:sat(U1*c(f,4,0)-U0*c(f,4,1),g) for n,f in F.items()}
Q=sat(c(V[17],3,0),g)
print('high17 t-slope and intercept',S.degrees(),Q.degrees(),flush=True)
M={}
R=None
for m,n in combinations((15,18,19,23),2):
 a,b=V[m],V[n]
 f=sat(c(a,3,0)*c(b,3,1)-c(a,3,1)*c(b,3,0),g)
 y=sat(Q.resultant(f,'q'),g)
 if not y:continue
 u=sat(S.resultant(y,'b'),g)
 if not u:continue
 R=u if R is None else R.gcd(u)
 M[m,n]=y.to_dict()
 print('pair and cumulative exact norm',m,n,u.degrees(), R.degrees(),flush=True)
 if R.total_degree()==0:break
assert R
print('r factors',[(z.degrees(),e,str(z) if z.total_degree()<10 else None) for z,e in R.factor()[1]],flush=True)
dump((S.to_dict(),g.to_dict(),M,R.to_dict()),(root/'mf25-critical-prefix-zero-high17-projected.pkl').open('wb'))
