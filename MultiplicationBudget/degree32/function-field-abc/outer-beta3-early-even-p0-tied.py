"""Certify the leading dependencies in the tied active early-even p0 chart."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-p0-fast-t.py').read_text()
exec(src[:src.index('S={p:0')])
theta=symbols('theta')
assert expand(out[23,(1,0)].subs(p,0)+10*a*(8*h-3*U))==0
S={p:0,h:3*U/8}
assert expand((out[17,(3,0)]+theta*out[17,(0,1)]).subs(S)-3*theta*k)==0
S[k]=0
assert expand(out[19,(1,0)].subs(S)-2*(v-U*l/8))==0
S[v]=U*l/8
assert expand((out[15,(3,0)]+theta*out[15,(0,1)]).subs(S)-U*(-64*a+3*theta*l)/2)==0
assert expand(expr(lo[5]).subs(S).subs({A:0})-3*r*r*(r*U-8*J0)/8)==0
S.update({h:3*J0/r,U:8*J0/r,v:l*J0/r,i:a*r/3-2*b*l/r,A:0,F:0,u:2*a*J0/r})
R=expand(expr(R10).subs(S))
assert expand(R+(16*a*b*r*r+12*b*b*l+9*l*r**3)/(3*r))==0
for n in (5,6,11,3,'prefix'):
    assert expand(expr(lo[n]).subs(S))==0, n
assert expand(expr(lo[7]).subs(S)-2*J0*R/r)==0
print('208: H15 depends on H18 at the tied early-even profile; R7 depends on R10.')
print('208: all initial even and class-three rows listed in the note are compatible with the remaining support condition.')
