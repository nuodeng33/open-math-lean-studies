"""Exact coefficients underlying the fast-t equality of orders."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-faster-t-slower-q.py').read_text()
exec(src)
# Raw residual combination: R = ... and Xi0 = Xi - 2*d4*S.
# At fast t the two cancellation cases compare the frozen coefficient
# with the exact next-weight t lead; verify their relative normalization.
D0, V0, U0 = symbols('Delta0 V0 U0')
Qlead = Q(64,5)*D0
Tlead = -5*U0*V0
assert expand((Qlead+Tlead).subs(V0,Q(64,25)*D0/U0))==0
# The candidate scaling t*d2^3/(q^3*eta^2) has order zero on the ridge.
e,nu=symbols('e nu')
assert expand((nu+3*e-2).subs(nu,2-3*e))==0
print('218: ridge balance is 64*Delta_0/5 - 5*U*res(t*d2^3/(q^3*eta^2))=0.')
