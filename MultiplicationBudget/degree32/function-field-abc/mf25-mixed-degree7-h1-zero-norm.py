"""Exact b/r candidate support for the H1-zero subchart."""
from pickle import dump
from pathlib import Path
from flint import ctx
ctx.threads=1
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
R=P.resultant(h1,'b')
g0=base(guard)
print('H1 b/r degrees',h1.degrees(),'resultant degree',R.degrees(),flush=True)
fac=R.factor()[1]
print('H1 norm factors',[(f.degrees(),e,str(f) if f.degrees()[1]<10 else None) for f,e in fac],flush=True)
dump((P.to_dict(),g0.to_dict(),{'H1':h1.to_dict()},R.to_dict()),(root/'mf25-mixed-degree7-h1-zero-norm.pkl').open('wb'))
