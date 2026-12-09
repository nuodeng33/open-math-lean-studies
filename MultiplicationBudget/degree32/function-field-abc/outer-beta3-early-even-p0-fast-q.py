"""p0/r-unit early even with faster q: off-diagonal affine H19 obstruction."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-p0-fast-t.py').read_text()
exec(src[:src.index('S={p:0')])
from sympy import groebner
S={p:0,a:0,h:0,i:-2*b*l/r,A:0,F:0,u:0}
assert out[17,(3,0)]==-64*h
assert expand(out[19,(1,0)].subs(S)-2*(U*l+v))==0
N=[expand(expr(lo[n]).subs(S)) for n in (5,11,7)]
assert N[0]==-3*J0*r*r-6*b*k*r
assert expand(N[1]+2*l*(2*J0*b+U*b*r+3*k*r*r)/r)==0
assert expand(N[2]+l*(6*J0*r*r+4*U*b*b+3*U*r**3-6*b*k*r)/r+3*r*r*v)==0
# Check reductions without adjoining a square root of r. Invert only b,r,l (units).
z=symbols('z')
I=groebner([4*b*b+3*r**3,J0*r+2*b*k,
            2*J0*b+U*b*r+3*k*r*r,9*l*J0+3*r*v,z*b*r-1],z,k,U,v,b,r,l,J0)
for f in (U*r+4*J0, v*r+3*l*J0, 2*r*(U*l+v)+14*l*J0):
    assert I.reduce(f)[1]==0
print('Faster q forces a=h=0; p0 r-unit low rows force rU=-4J0, rv=-3*l*J0.')
print('H19 affine slope at order e+3 is -14*l*J0/r, impossible at a q-pole.')
