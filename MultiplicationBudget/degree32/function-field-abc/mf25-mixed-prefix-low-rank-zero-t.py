"""Missing high17 t-pivot in the alternative low-inverse chart."""
from pathlib import Path
from pickle import load,dump
root=Path('/tmp')
old,new,W0,data=load((root/'mf25-mixed-prefix-low-rank-regular-high.pkl').open('rb'))
h=Path(__file__).with_name('mf25-mixed-prefix-low-rank-regular-project.py').read_text()
exec(h[h.index('head='):h.index('s=head[')])
exec(head[head.index('def row('):head.index('F={')])
F={n:row(d) for n,d in data.items()}
P=lift(cv(old))
base=lift(guard)
s0=sat(c(F[17],3,1),base)
print('slope degrees',s0.degrees(),flush=True)
Y=P.resultant(s0,'b')
print('slope/old overlap r norm',Y.degrees(),[(u.degrees(),m,str(u) if u.total_degree()<10 else None) for u,m in Y.factor()[1]],flush=True)
dump((P.to_dict(),base.to_dict(),{0:s0.to_dict()},Y.to_dict()),(root/'mf25-mixed-prefix-low-rank-zero-t.pkl').open('wb'))
