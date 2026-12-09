"""Project the t=unknown high compatibility when first t17 slope vanishes."""
from pathlib import Path
from pickle import dump
s=Path(__file__).with_name('mf25-p0-high-t-loss-active.py').read_text()
exec(s[:s.index("N=sat(P.resultant")])
V={n:sat(ins(X,1,T0,T1),G) for n,X in Y.items() if n!=17}
print('t loss P and affine-s determinant',P.degrees(),A.degrees(),flush=True)
R0=pair(V[18],V[15],4)
for n in (23,19):
 s1,s0=c(V[n],2,1),c(V[n],2,0)
 guard=G*s1
 Q=sat(ins(R0,2,s0,s1),guard)
 print(n,'s pivot, reduced final t compat',s1.degrees(),Q.degrees(),flush=True)
 if P and Q:
  ww=sat(P.resultant(Q,'q'),guard)
  print(n,'candidate b norm',ww.degrees(),[(w.degrees(),m,str(w) if w.total_degree()<9 else '') for w,m in ww.factor()[1]],flush=True)
  if not ww:
   g=P.gcd(Q)
   print(n,'actual q common factor',g.degrees(),flush=True)
 dump((names,guard.to_dict(),P.to_dict(),Q.to_dict(),s0.to_dict(),s1.to_dict(),V['freeze'].to_dict()),
  open(f'/tmp/mf25-p0-high-t-loss-full-{n}.pkl','wb'))
