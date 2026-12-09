# 206. Early class-two, p=0/r-unit: faster t forbids a q-pole

Keep the active tilt and later odd hypotheses of 205, p=0 and
r a unit. The minimum class-two order is e∈(0,2); require normalized
D1 to have exact order three, with leading coefficient J0≠0.
Assume a t-pole with v_val(t)<3 min(v_val(q),0). Then q cannot
have a pole. In fact its order-zero residue vanishes and the frozen
first odd coefficient U satisfies rU=8J0.

By 205 the leading homogeneous system at order e forces b=l=0,
i=ar/3 and a≠0. The exact high27 prefix bounds D7,C3 by e+3.
The isolated-D3 argument of 196 in the p=0/r-unit source then
bounds the entire class-three layer by e+3: all mixed forcing
has order at least e+3, cubic odd forcing at least nine, and frozen
class-three forcing at least five. Any earlier D3 would survive
alone linearly in row 7 with coefficient −3r²≠0.

The exact H17 coefficients have orders at least three, and its t
slope there is 3k after p=0. The strict rate inequality gives k=0.
The corrected H15 coefficients have orders at least e+3 and its
t slope at that order reduces to 3v after b=l=k=p=0. Hence v=0.
These bounds are tested coefficientwise at the endpoints e=0,2,
without substituting an unbounded q into a truncated row.

At order three the original R5 equation is r²(rh−3J0)=0, so
h≠0. At order e+3, the affine H23 has zero constant coefficient
and q coefficient −80ah, a unit in the scaled residue. A q-pole
would make this term uniquely leading, contradiction. For integral
q the same row pins its residue to zero. The high27 prefix gives
u=a(U−2h); at order e+3, row R11 now gives
`16ar(−J0−Ur+3hr)/3=0`, or rU=8J0. R3 gives the same
condition, not an additional exclusion. These mixed leading low
rows use one early even input and one order-three odd input, with
higher products above e+3. The proof uses the original r ratio,
not a quadratic normalization.

The remaining integral-q/zero-residue case is not eliminated.
Neither the tied case nor the loss of the J0 or tilt unit is covered.
Run `./replay-outer-beta3-early-even-p0-fast-t.sh` with Python,
SymPy and python-flint to verify all coefficient claims.
