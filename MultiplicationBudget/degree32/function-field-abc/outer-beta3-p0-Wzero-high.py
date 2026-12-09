"""Outer coefficients on the alternate odd-inverse W=0 charts (research scout)."""
from pathlib import Path
from sys import argv
free=argv[1] if len(argv)>1 else 'k'
D=Path(__file__).resolve().parent
source_text=(D/'mf25-resonance-p0-Wzero-generate.py').read_text()
i=source_text.index('for n,row in hi.items():')
exec(source_text[:i])
ti=source.index('t')
Z=hi[15].copy()
for e,d in hi[23].items():
 e=e[:ti]+(e[ti]+1,)+e[ti+1:]
 Z[e]=Z.get(e,0)+d
hi[15]={e:d for e,d in Z.items() if d}
exec(source_text[i:].replace("f'/tmp/mf25-resonance-p0-Wzero-{free}.pkl'","f'/tmp/mf25-outer-p0-Wzero-exact-high-{free}.pkl'"))
for n in (19,23,17,18,15):
 F=Out[n]
 support=sorted({(e[names.index('q')],e[names.index('t')]) for e in F.to_dict()})
 assert set(support)<=set([(0,0),(1,0)] if n in (19,23) else [(0,0),(0,1),(1,0),(2,0),(3,0)])
 print(n,support,flush=True)
