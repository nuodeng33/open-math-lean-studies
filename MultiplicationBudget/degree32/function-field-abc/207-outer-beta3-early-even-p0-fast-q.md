# 207. Early class two, p=0/r-unit: strictly faster q contradicts H19

Keep the hypotheses of 206 on the input orders and active tilt/J0
units, with p=0 and r a unit. Instead let q have a pole and q³
strictly dominate t. Then this place is impossible. The proof
does not normalize r by a square root.

The early even H18 cubic coefficient of 205 gives a=0; L6,
L10 then give i=−2bl/r and 4b²+3r³=0, so l and b are units at
their respective initial weights. As in 206 the low argument bounds
class-three by e+3. H17 at weight three has q-cubic coefficient −64h
and all other coefficients have order at least three; strict dominance
forces h=0.

At their initial weights, R5, R11 and R7 respectively reduce to
* `−3r(J0*r+2*b*k)`;
* `−2l(2*J0*b+U*b*r+3*k*r²)/r`;
* `−l(6*J0*r²+4*U*b²+3*U*r³−6*b*k*r)/r−3*r²*v`.
Here u=0 at weight e+3 by the exact high27 prefix when a=h=0.
The rows are exact homogeneous or mixed linearizations as in 206.
Combining them with 4b²+3r³=0 gives rU=−4J0 and rv=−3lJ0. Thus
the H19 q slope at weight e+3, namely 2(Ul+v), equals −14lJ0/r,
which is nonzero. Since its constant coefficient has weight at
least e+3 and H19 involves no t after the exact prefix, the q-pole
cannot cancel. The replay checks the low reductions over the
original residue ratios, without a choice of lifted coordinates.

Together with 206, this removes the unequal-rate cases with a
q-pole on this early-even active subchart. Tied poles and integral
q remain. Neither other quartic supports nor global B parity
are addressed.

Run `./replay-outer-beta3-early-even-p0-fast-q.sh` with Python,
SymPy and python-flint.
