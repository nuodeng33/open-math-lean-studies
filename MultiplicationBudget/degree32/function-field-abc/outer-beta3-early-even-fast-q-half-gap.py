"""Scalar cone reduction for the higher-rate complement of 237."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-affine-feedback.py').read_text())
# Independent nonnegative generators: major=3e+2d-2, gap=g-d.
major,gap=symbols('major gap')
assert expand((3*(e0+de)-2)-(3*e0+2*de-2+de))==0
assert expand((3+2*e0+g0-(5-e0-de))-(3*e0+2*de-2+g0-de))==0
assert expand((3+2*e0-(5-e0-2*de))-(3*e0+2*de-2))==0
assert expand((e0+(5-e0-2*de)+g0-5)-(g0-2*de))==0
assert expand((3+3*e0+g0-5)-(3*e0+2*de-2+g0-2*de))==0
# Recheck all fixed R removals at their conservative e bounds.
lower(E.coeff_monomial(q*q).xreplace(change)-Q(20,3)*(8*d[2]-3*Y[2])*T17.xreplace(change)-Z2,ends_0)
assert expand(E.coeff_monomial(q*q).xreplace(change)-Q(20,3)*(8*d[2]-3*Y[2])*T17.xreplace(change)-Z2)==0
assert Poly(Z2,m).nth(0).free_symbols <= {d[2],d[4],*Y.values()}-{0,1}
lower(Poly(Z2,m).nth(0),ends_C)
assert expand((e0+de)+(5-e0-2*de)+g0-5)==g0-de
assert expand((5+g0-2*de)+de-5)==g0-de
assert expand((5+g0-2*de)+2*g0-5)==3*g0-2*de
assert expand((3+3*e0+2*g0-5)-(3*e0+2*de-2))==2*(g0-de)
print('238: retaining the actual d2 order closes every faster-q place with 0 < delta < gamma.')
