"""Research scout: build the outer high rows before separately scaling each row."""
from pathlib import Path
from sys import argv
D=Path(__file__).resolve().parent
free=argv[1] if len(argv)>1 else 'a'
src_path=D/'mf25-resonance-p0-low-singular-high.py'
template=src_path.read_text()
template=template[:template.index('for n,row in hi.items():')]
exec(template)
ti=source.index('t')
P=hi[15].copy()
for e,d0 in hi[23].items():
 e=e[:ti]+(e[ti]+1,)+e[ti+1:]
 P[e]=P.get(e,0)+d0
hi[15]={e:c for e,c in P.items() if c}
for n,row in hi.items():
 Y=read(row);md=max(sum(v[k] for k in C) for v,c in Y)
 out=K.constant(0)
 for v,c0 in Y:
  z0=Dtotal**(md-sum(v[k] for k in C))
  for k in C:
   if v[k]:z0*=C[k]**v[k]
  if v['J0']:c0=c0//vars['J0']**v['J0']
  out+=c0*z0
 Z[n]=sat(out,G)
 sp=sorted(set((e[names.index('q')],e[names.index('t')]) for e in Z[n].to_dict()))
 assert set(sp)<=set( [(0,0),(1,0)] if n in (19,23) else [(0,0),(0,1),(1,0),(2,0),(3,0)] ),(n,sp)
 print(n,[(q,t,len(c(c(Z[n],'q',q),'t',t).to_dict())) for q,t in sp],flush=True)
dump((names,G.to_dict(),{n:X.to_dict() for n,X in Z.items()}),open('/tmp/mf25-outer-p0-Dzero-first-high-'+free+'.pkl','wb'))
