"""Affine bootstrapping at the simultaneous q²-coefficient cancellations."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-interface-lower-r3.py').read_text())

# H18: lower fixed q coefficients cannot affect the interface at e+gamma.
for j in (0,1):
    for ex,cc in Poly(P[18].coeff_monomial(q**j),*boxes).terms():
        if cc:
            w0=sum(w[0]*n for w,n in zip(boxes.values(),ex))
            w1=sum(w[1]*n for w,n in zip(boxes.values(),ex))
            assert w0>=0 and w0+2*w1>=2

# Affine equation after substituting D=(q-2p)S-Xi0.
qq,pp,cc,SS,XX,TT,BB,cc7=symbols('qq pp cc SS XX TT BB cc7')
F=(qq+cc)*(qq-2*pp)-pp**2/2
assert Poly(F,qq).LC()==1
assert expand((qq+cc)*((qq-2*pp)*SS-XX)-pp**2*SS/2
              -cc7*TT-BB-(F*SS-(qq+cc)*XX-cc7*TT-BB))==0

# Express all relevant affine valuation gaps on their indicated cones as
# nonnegative sums of strictly positive generators (some may be zero only
# at a weak bound).  Equality K+2*gamma=5 is allowed on the low side.
ee,gg,ff,MM=symbols('ee gg ff MM')
N0=3+2*ee; K0=3+3*ee
slack=ff-ee-gg
high=3*ee+2*gg-2
ml=5-ee-gg-MM
nl=N0+gg-MM
target=MM+ee-gg
assert expand(5-2*gg-target-ml)==0
assert expand(MM+ff-2*gg-target-slack)==0
assert expand(3+3*ff-gg-target-(nl+2*gg+3*slack))==0
assert expand(3+3*ff-target-(nl+3*gg+3*slack))==0
assert expand(5-target-(ml+2*gg))==0
assert expand(MM+ff-target-(2*gg+slack))==0
L=5-ee-2*gg; M0=5-ee-gg
assert expand(N0-L-high)==0
assert expand(K0-(L+ee)-high)==0
assert expand(M0+ff-5-slack)==0
assert expand(3+3*ff-5-(high+gg+3*slack))==0
assert expand(M0+ee-(5-gg))==0
M0=N0+gg
assert expand(M0+ff-(K0+2*gg)-slack)==0
assert expand(3+3*ff-(K0+3*gg)-3*slack)==0
assert expand(5-K0-(2*gg-high))==0
print('242: affine feedback and original low rows exclude kappa=20/3.')
