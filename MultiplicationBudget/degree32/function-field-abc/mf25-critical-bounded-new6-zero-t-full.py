from pathlib import Path
from pickle import load,dump
a=Path(__file__).with_name('mf25-critical-bounded-new6-zero-t.py').read_text()
exec(a[:a.index('print(\'slope degrees\'')])
Q0=sat(c(F[17],3,0),base)
A,B0=(sat(F[i],base) for i in (23,19))
assert A.degrees()[3]==0 and B0.degrees()[3]==0
rows={0:s0}
for j,X,Z in [(1,A,B0),(2,A,Q0),(3,B0,Q0)]:
 D=sat(X.resultant(Z,'q'),base)
 if D:rows[j]=D
Y=P.resultant(s0,'b')
for j,Z in rows.items():
 if not j:continue
 D=P.resultant(Z,'b')
 if D:Y=Y.gcd(D)
 print('q compatibility',j,Y.degrees(),flush=True)
print('full zero-t support',[(u.degrees(),m,str(u) if u.total_degree()<11 else None) for u,m in Y.factor()[1]],flush=True)
dump((P.to_dict(),base.to_dict(),{j:Z.to_dict() for j,Z in rows.items()},Y.to_dict()),(root/'mf25-critical-bounded-new6-zero-t-full.pkl').open('wb'))
