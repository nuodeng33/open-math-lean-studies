"""Compute the original row values on the b-linear projected component."""
from pathlib import Path
from pickle import load
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy import QQ,factor
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
drop=1
A,_=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
rows=load(open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','rb'))
L,z=field('r',QQ)
b0=(3*z*z-4*z+1)/(2*z-3)
def pol(D):
 return sum(L(QQ(int(x.numerator),int(x.denominator)))*b0**int(i)*z**int(j) for (i,j),x in D.items())
def cv(E):
 return pol(E[0])/pol(E[1])
Z={}
for n,F in rows.items():
 Z[n]={(j,k):cv(v) for (i,j,k),v in F.items() if i==0}
t0=-Z[17].get((0,0),L.zero)/Z[17][1,0]
s0=-Z[23].get((0,0),L.zero)/Z[23][0,1]
def ev(D):
 return sum(v*(t0**i if i else L.one)*(s0**j if j else L.one) for (i,j),v in D.items())
assert all(not ev(F) for F in Z.values())
V=[cv(a)+s0*cv(b) for a,b in A]
read=[cv((dict(x.numer),dict(x.denom))) for x in m[1][:5]]
print('q,t,s:',0,factor(t0.as_expr()),factor(s0.as_expr()),flush=True)
print('all original high rows vanish; R10=',factor(sum(x*y for x,y in zip(V,read)).as_expr()),flush=True)
