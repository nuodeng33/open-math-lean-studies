"""Read q_H and the remaining free coordinate at r=1,b=0, with original rows."""
from pickle import load
from flint import fmpq
from pathlib import Path
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
def tr(F):
 out={}
 for k,a in F.to_dict().items():
  if not k[0]:out[k[2:]]=out.get(k[2:],fmpq(0))+a
 return out
def ev(D,q0,l0=0):
 return sum((a*q0**i*l0**k for (i,j,k),a in D.items()),fmpq(0))
assert ev(tr(guard),0)
h00=ev(tr(H),0);h11=ev(tr(H),1)-h00;assert h11
q0=-h00/h11
assert not ev(tr(K),q0)
cols={n:(ev(tr(v),q0),ev(tr(v),q0,1)-ev(tr(v),q0)) for n,v in G.items() if n!=23}
print('q_H and original cleared low-coordinate rows at r=1,b=0:',q0,cols,flush=True)
todo=[-a/b for a,b in cols.values() if b]
if todo:
 l0=todo[0];assert all(a+b*l0==0 for a,b in cols.values())
 t0=-ev(tr(T),q0,l0)/ev(tr(pivot),q0,l0)
 print('r=1,b=0 original q,t,free l',q0,t0,l0,flush=True)
else:print('all affine coefficients vanish?',all(not a for a,b in cols.values()),flush=True)
