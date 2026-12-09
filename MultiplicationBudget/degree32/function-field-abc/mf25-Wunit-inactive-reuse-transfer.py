"""Compare exact bounded inactive resonance rows to the earlier mixed certificate."""
from pathlib import Path
from pickle import load
from sympy.polys.rings import ring
p=Path(__file__).with_name('mf25-q-pole-low-projection.py')
s=p.read_text()
exec(s[:s.index('from sympy import groebner')])
assert not pzero
RB,RF=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
def rec(uv):
 u,v=uv
 return K(K.ring.from_dict(u))/K(K.ring.from_dict(v))
T,q,t,F=ring('q,t,F',K)
# The third indeterminate is the old free l slot, not the frozen response.
vv=[T.ground_new(rec(a))+F*T.ground_new(rec(b)) for a,b in RB]
old=load(open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','rb'))
src,low,high,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
subst={key:T(0) for key in src}
subst.update(dict(zip(('a','l','i','u','v'),vv)))
subst.update(p=T(1),F=T(1),J0=T(1),b=T.ground_new(b),r=T.ground_new(r),q=q,t=t,h=T.ground_new(h9),k=T.ground_new(h5))
def ev(d):
 z=T.zero
 for a,c in d.items():
  p=T.ground_new(K(c))
  for nn,e in zip(src,a):
   if e:p*=subst[nn]**e
  z+=p
 return z
for i,row in high.items():
 x=T.from_dict({k:rec(c) for k,c in old[i].items()})
 assert ev(row)==x
 print('exact same high row',i,flush=True)
assert not ev(low[6]) and not ev(low[11]) and not ev(low[7]) and not ev(low[3])
print('four original low rows verified; true prefix is the same additional row',flush=True)
