"""t-loss: q is algebraic, isolate the locus where neither high linear row fixes free-a."""
from pathlib import Path
from itertools import combinations
z=Path(__file__).with_name('mf25-resonance-active-low-singular-project.py').read_text()
exec(z[:z.index('print(')])
A=sat(t1,guard)
assert A.degrees()[4]==0
Z=[sat(t0,guard)]+[sat(c(R[i],'g',j),guard) for i in (23,19) for j in (1,0)]
C={}
B=None
for i,j in combinations(range(len(Z)),2):
 q0=sat(Z[i].resultant(Z[j],'q'),guard)
 if not q0:continue
 r0=sat(A.resultant(q0,'b'),guard)
 if not r0:continue
 C[i,j]=q0.to_dict()
 B=r0 if B is None else B.gcd(r0)
 print('pair',i,j,'r-norm degree',r0.degrees(),B.degrees(),flush=True)
 if B.total_degree()==0:break
assert B
print('remaining r factors',[(f.degrees(),m,str(f) if f.total_degree()<12 else '') for f,m in B.factor()[1]],flush=True)
dump((A.to_dict(),guard.to_dict(),C,B.to_dict()),open('/tmp/mf25-resonance-active-low-singular-t-free-g.pkl','wb'))
