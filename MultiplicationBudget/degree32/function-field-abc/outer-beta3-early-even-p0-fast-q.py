"""Corrected p0/r-unit early-even profile when q strictly dominates."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-p0-fast-t.py').read_text()
exec(src[:src.index('S={p:0')])
from sympy import groebner
assert expand(out[17,(3,0)]+64*h-24*U)==0
S={p:0,a:0,h:3*U/8,i:-2*b*l/r,A:0,F:0,u:0}
assert expand(out[19,(1,0)].subs(S)-2*(v-U*l/8))==0
N=[expand(expr(lo[n]).subs(S)) for n in (5,11,7,3)]
assert expand(N[0]-3*r*(-8*J0*r+U*r*r-16*b*k)/8)==0
assert expand(N[1]+(16*J0*b*l-U*b*l*r-8*b*r*v+24*k*l*r*r)/(4*r))==0
assert expand(N[2]+(48*J0*l*r*r+8*U*b*b*l-3*U*l*r**3-48*b*k*l*r+24*r**3*v)/(8*r))==0
assert expand(N[3]+4*b*(-J0*l*r-2*b*k*l+r*r*v)/r)==0
z=symbols('z')
I=groebner([4*b*b+3*r**3, -8*J0*r+U*r*r-16*b*k, 8*v-U*l,
            16*J0*b*l-U*b*l*r-8*b*r*v+24*k*l*r*r, z*b*r*l-1],
           z,k,J0,U,v,b,r,l)
for f in (U*r-8*J0,k,8*v-U*l):
    assert I.reduce(f)[1]==0
assert all(expand(x.subs({U:8*J0/r,v:l*J0/r,k:0})).subs(b*b,-3*r**3/4).expand()==0 for x in N)
print('Faster q forces a=0 and h=3*U/8, not h=0.')
print('Affine H19 forces v=U*l/8; low constraints give U*r=8*J0 and k=0.')
print('Initial rows are compatible; no exclusion at this weight.')
