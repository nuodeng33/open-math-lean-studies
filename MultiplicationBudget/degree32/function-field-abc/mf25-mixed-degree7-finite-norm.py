"""Finite support on q=q_H where E23 linear q slope is invertible; excludes neither other q at special points nor slope-zero points."""
from pathlib import Path
from pickle import load,dump
from flint import ctx,fmpq_mpoly_ctx
ctx.threads=1
s=Path(__file__).with_name('mf25-supra-mixed-pone-finite-project.py').read_text()
exec(s[:s.index('from itertools import combinations')])
fac,_=load((root/'mf25-supra-mixed-pone-common-component.pkl').open('rb'))
P=next(f for f,e in B.from_dict(fac).factor()[1] if f.degrees()[0]==7)
def base(f):
 z=f.to_dict()
 assert all(not any(k[2:]) for k in z)
 return B.from_dict({k[:2]:a for k,a in z.items()})
h1,h0=base(c(H,2,1)),base(c(H,2,0))
assert h1 and P.gcd(h1).total_degree()==0 and not (base(c(K,2,0))*h1-base(c(K,2,1))*h0)%P
g=base(guard)*h1
def sub(f,m):
 return sum((base(c(f,2,k))*(-h0)**k*h1**(m-k) for k in range(f.degrees()[2]+1)),B.constant(0))%P
def basis_reduce(f):
 # Removing factors dividing a known unit preserves the zero locus on this chart.
 return sat(f,g)
Z={n:[sub(c(G[n],4,j),G[n].degrees()[2]) for j in (0,1)] for n in (15,18,19)}
from itertools import combinations
save={}
NR=None
for m,n in combinations(Z,2):
 F0=basis_reduce((Z[m][0]*Z[n][1]-Z[m][1]*Z[n][0])%P)
 print('reduced minor',m,n,F0.degrees() if F0 else None,flush=True)
 if not F0:continue
 R0=basis_reduce(P.resultant(F0,'b'))
 print('exact r norm degree',R0.degrees(),flush=True)
 NR=R0 if NR is None else NR.gcd(R0)
 save[m,n]=F0.to_dict()
 print('intersection r-degree',NR.degrees(),flush=True)
 if NR.total_degree()==0:break
assert NR
print('factor degrees',[ (f.degrees(),e) for f,e in NR.factor()[1]],flush=True)
dump((P.to_dict(),g.to_dict(),save,NR.to_dict()),(root/'mf25-mixed-degree7-finite-norm.pkl').open('wb'))
