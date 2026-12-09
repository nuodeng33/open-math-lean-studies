"""Specialize the true J-loss point in its exact r61 number field."""
from pathlib import Path
from pickle import load,dump
from flint import fmpq_poly
s=Path(__file__).with_name('mf25-resonance-one-parameter-active.py').read_text()
exec(s[:s.index("print('s-free low determinant")])
rr,H,*_=next(x for x in load(open('/tmp/mf25-resonance-active-low-singular-J-loss-fibers-1-3-19-61.pkl','rb')) if len(x[0])==62)
assert len(H)==2 and H[1]==[1]
fr=fmpq_poly(rr);b=-fmpq_poly(H[0])
mx=max(Q.degrees()[0] for Q in [W,hn,kn,D,*N.values(),*(x for row in M for x in row)])
bp=[fmpq_poly([1])]
for i in range(mx):bp.append((bp[-1]*b)%fr)
def spec(X):
 data={}
 for (i,j,*v),a in X.to_dict().items():
  key=tuple(v)
  data.setdefault(key,{}).setdefault(i,{})[j]=a
 out={}
 for k,form in data.items():
  w=fmpq_poly()
  for i,d in form.items():w=(w+bp[i]*fmpq_poly([d.get(j,0) for j in range(max(d)+1)]))%fr
  if w:out[k]=list(w)
 return out
V={n:spec(P) for n,P in N.items()}
print('D vanishes identically?',not spec(D),flush=True)
for k,x in V.items():print('augmentation',k,sorted(x),flush=True)
dump((list(fr),list(b),[spec(W),spec(hn),spec(kn)],V,[[spec(x) for x in row] for row in M]),open('/tmp/mf25-resonance-active-low-singular-J61-low.pkl','wb'))
