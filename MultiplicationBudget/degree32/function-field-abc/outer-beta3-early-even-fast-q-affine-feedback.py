"""Actual d2 order in the faster-q affine bootstrap."""
from pathlib import Path
exec(Path(__file__).with_name('outer-beta3-early-even-fast-q-medium-pole.py').read_text())
assert DX.as_expr().free_symbols <= {m,d[2],d[4],*Y.values()}-{0,1}
# The B* estimates are in the actual d2 order f: all other
# variables here are frozen slots or the integral p.
lower(DX.nth(0),ends_C)
lower(DX.nth(1),ends_e)
for jj in range(2,DX.degree()+1):
    lower(DX.nth(jj),ends_0)
# Independent scalar slope differences.
e0,g0,de=symbols('e0 gam de')
f0=e0+de
assert expand((5-f0)-(3+2*e0+de))==2-3*e0-2*de
assert expand((3+2*e0+3*g0-2*de)-(3+2*e0+de))==3*(g0-de)
print('237: actual d2 weights and affine feedback remove gamma >= 2e+2delta.')
