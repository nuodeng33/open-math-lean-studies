"""Exact forcing bounds after the universal odd first layer, at all q,t rates."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-punit-odd-exception.py').read_text())

fix={d[3]:3*Y[3]/8,d[7]:d[4]*Y[3]/4,d[11]:d[8]*Y[3]/8,d[9]:d[6]*Y[3]/8}
convBase={z:(base,inc) for z,(_,base,inc) in conv.items()}
Nends=[(0,3),(1,5),(2,5)]
Mends=[(0,3),(Q(2,3),5),(2,5)]
for n in (17,23,19,15):
    F=expand((H[n]-(Y[3]*H[18]/2 if n==15 else 0)).subs(d[5],D7exact).subs(fix,simultaneous=True))
    for mon,c0 in Poly(F,q,t).terms():
        for powers,co in Poly(c0,*convBase).terms():
            w=[sum(convBase[z][j]*ee for z,ee in zip(convBase,powers)) for j in (0,1)]
            assert all(w[0]+w[1]*e>=low for e,low in (Nends if n==17 else Mends)),(n,mon,w)
print('264: exact high baseline bounds hold coefficientwise, including corrected H15 minus Y3*H18/2.')

# Independent exact low identities: monic division uses the full quartic even divisor,
# not its residue patch. The classes are Z/4 degrees.
x,pp,rr,bb,aa,ell,ii,UU=symbols('x pp rr bb aa ell ii UU')
def px(e): return Poly(e,x)
Dq=px(x**12+pp*x**8+rr*x**4+bb)
Eq=px(aa*x**10+ell*x**6+ii*x**2)
Hq=px(UU*(3*x**9+2*pp*x**5+rr*x)/8)
Tq=px(UU*(2*aa*x**7+ell*x**3)/8)
QB0,RB0=divmod(px(x**32),Dq)
QB1,RB1=divmod(-Eq*QB0,Dq)
QO0,RO0=divmod(px(UU*x**29)-Hq*QB0,Dq)
RO1=(-Eq*QO0-Hq*QB1-Tq*QB0).rem(Dq)
assert expand(RO0.nth(5)-UU*RB0.nth(8)/4)==0
assert RO1.nth(11)==0
assert expand(RO1.nth(7)-UU*RB1.nth(10)/4)==0
assert expand(RO1.nth(3)+UU*aa*RB0.nth(8)/4-UU*(RB1.nth(6)+2*aa*RB0.nth(8))/8)==0
print('264: original low baseline cancels through the requisite even classes before taking residues.')

# The matrix used for the delayed first differences is exactly a linearization
# of the homogeneous equations already certified in 259--263.
odds=[h,k,J0,v]
for poly in lls:
    assert all(sum(m)<=1 for m,c0 in Poly(poly,*odds).terms() if c0)
for (_,mon),poly in out.items():
    assert all(sum(m)<=1 for m,c0 in Poly(poly,*odds).terms() if c0)
# Only pure even terms occur in H18 at the early initial weight:
# its subtraction in H15 therefore has no odd-defect linearization at 3+e.
for (_,c0) in Poly(H[18].subs(d[5],D7exact),q,t).terms():
    for powers,co in Poly(c0,*convBase).terms():
        if any(powers[list(convBase).index(d[j])] for j in (3,7,9,11)):
            wa,wb=[sum(convBase[z][j]*ee for z,ee in zip(convBase,powers)) for j in (0,1)]
            assert wa>=0 and wa+2*wb>=2 and (wa,wb)!=(0,1)
print('264: delayed odd linearization reuses the certified bounded and dominant-pole ranks.')
