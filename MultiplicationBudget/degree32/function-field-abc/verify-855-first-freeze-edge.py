"""Check the two exact endpoint jets used on the open first-freeze edge."""
import sys
from pathlib import Path
from sympy import Poly,sympify,symbols,cancel,factor
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap,b,U=symbols("L0 P0 S0 q0 delta0 f0 g0 z0 w4 w6 w7 w9 wk B U")
v=(L,P,S,q,d,F,G,Z,f4,f6,f7,f9,kap)
local={str(x):x for x in (*v,b,U)}
w0=(3,2,1,5,3,1,1,1,5,6,5,6,6)
w1=(4,2,0,4,2,0,0,0,4,4,4,4,4)
def parse(d):
 out={}
 for line in (root/d/'run.log').read_text().splitlines():
  if 'WEIGHTED C5star ' not in line:continue
  _,_,k,z=line.split(' ',3)
  out[int(k)]=Poly(sympify(z,locals=local).expand(),*v)
 return out
def face(p,w,t):
 return Poly.from_dict({a:c for a,c in p.terms() if c and sum(x*y for x,y in zip(a,w))==t},*v)
a=parse('mf844-Lunit-h25-F9-curve-upper-weight-C5star')
b0=parse('mf855-Lunit-h25-first-freeze-vertex-C5star')
assert set(a)==set(range(1,10)) and set(b0)==set(range(1,9))
assert all(a[k].is_zero for k in range(1,9))
sub={k:b0[k].as_expr() for k in range(1,8) if not b0[k].is_zero}
if sub:
 print('UPPER SUBTARGET',sub)
 raise SystemExit(2)
joint0=face(a[9],w1,8)
joint1=face(b0[8],w0,9)
assert joint0==joint1
raw=joint0.as_expr()
red=cancel(raw.subs({S:-3*U*P**2/L,d:-U*P**3/(3*L),q:L*f9/(2*U*P**2)},simultaneous=True))
assert red==-7*b*L*f9/2
print('both endpoints agree; reduced first-freeze face:',factor(red))
