"""Remaining low J0 and s-affine pivot boundary supports."""
from pathlib import Path
from pickle import load,dump
p=Path(__file__).with_name('mf25-resonance-active-low-singular-pivots.py').read_text()
exec(p[:p.index("dd=sat")])
E=sat(D,W)
j1,j0=co(E,'J0',1),co(E,'J0',0)
assert j1 and j0
def crt(label,a,b,g):
 r=sat(a.resultant(b,'b'),g)
 print(label,'raw projection',r.degrees(),[(t.degrees(),m,str(t) if t.total_degree()<12 else '') for t,m in r.factor()[1]],flush=True)
 dump((a.to_dict(),g.to_dict(),{0:b.to_dict()},r.to_dict()),open(f'/tmp/mf25-resonance-active-low-singular-{label}.pkl','wb'))
crt('J-loss',j1,j0,W)
def clear(F):
 d=F.degrees()[2]
 return sat(sum((co(F,'J0',j)*(-j0)**j*j1**(d-j) for j in range(d+1)),K.constant(0)),W*j1)
S0,S1=(clear(co(N['a'],'s',i)) for i in (0,1))
crt('s-loss',S1,S0,W*j1)
