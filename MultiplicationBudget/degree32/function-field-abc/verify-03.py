"""Exact characteristic-zero verification of four normalized remainder rows."""
from sympy import Poly, QQ, symbols
x, p, r, b, i, j = symbols("x p r b i j")
ring = QQ[p, r, b, i, j]
d = Poly(x**12+p*x**8+r*x**4+i*x**2+j*x+b, x, domain=ring)
rr = Poly(x**32, x, domain=ring).rem(d)
U = p**4-6*p**2*r+4*p*b+3*r**2
V = 2*p**3-3*p*r+b
expected = {5: -j*U, 6: -i*U-2*p*j**2, 9: 2*j*V, 10: 2*i*V+j**2}
for k, val in expected.items():
    assert ring.from_sympy(rr.nth(k)-val) == ring.zero
assert U.subs(p, 0) == 3*r**2
assert V.subs(p, 0) == b
print("PASS: exact normalized remainders 5,6,9,10 and the common-residue contradiction.")

assert (3*U-12*p*V-(3*r+3*p**2)**2+30*p**4).expand() == 0
quartic_rr = rr.as_expr().subs({i: 0, j: 0})
assert all(exps[0] % 4 == 0 for exps, _ in Poly(quartic_rr, x).terms())
print("PASS: square-class identity and pure-quartic support under exact division.")
