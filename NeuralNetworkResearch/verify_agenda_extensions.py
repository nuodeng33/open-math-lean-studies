"""Exact rational arithmetic for the A4/A5 extension notes, not a proof checker."""
from fractions import Fraction as F

q = F(1,4)
S = 1-q
v = q*(1+3*S)/12
triangle = q*q/2+3*q**3/8
assert v == F(13,192)
assert triangle == F(19,512)
assert v-triangle == F(47,1536)

g = 120
lam = F(1,12*g)
t = F(1,2)
# Use log cosh(x) <= x^2/2, established in the written proof.
relu_upper = F(1,4)*(2*t*t)**2/2-t*t/2+3*g*lam*t*t
quad_upper = F(1,2)*(4*t**3)**2/2-2*t**3+3*g*lam*t*t
assert relu_upper == -F(1,32)
assert quad_upper == -F(1,8)
print("PASS exact rational constants: O4 jump",v-triangle,
      "O57 objective gap",-relu_upper,
      "O5 quadratic objective gap",-quad_upper)
