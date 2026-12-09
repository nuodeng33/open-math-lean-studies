# 132. Finish the J-only source pole in the original ordinary chart

Let h=1/J with b,r,q integral. The J-degrees of W,P,Q,s0
are 0,1,2,2, so tau = h W P_h Q_h / s0_h² up to its fixed
rational scalar. A pole requires the leading J coefficient
of s0 to vanish. It also requires the three leading high
coefficients to vanish. Eliminate q by pairing each high
with s0: the common projected curve is exactly b/r
bidegree (6,14).

Generically on (6,14), the q slope of the leading s0 is
nonzero and linear q recovery verifies all high leading
conditions and the leading homogenized guard C0. The
exact homogenized high rows lie locally in (s0_h,C0_h) by
direct elimination with the q pivot. A nonzero reconstructed
2x2 normal minor gives at least two independent high gradients
and hence exact local equality to that guard ideal, as in
117 and 127. Those centers cannot lift in the generic chart.
The q pivot exception r degrees are 3,6,42,60, and the
rank exception degrees, after certified good-prime pruning
by all minors, are 1,3,6,60. All even r degrees contribute
evenly. At the rational r=2/3 the actual b gcd for ranks
and for the pivot is 1. At the odd cubic the only exact b
root in either gcd is the true W-singular b of 114.

Off (6,14), the residual b-resultant and exact good-prime
support pruning leave r degrees 1,3,3,6,60,61. The even
degrees are harmless. Exact common residual b degree
bounds and witnesses exclude the rational root and one
cubic; the remaining cubic has only the true W-singular b
(a fourth power as b gcd). The degree-61 r factor has
one exact b root (double quadratic gcd), the same arithmetic
center as in 124. For J=(infinity), its leading q polynomials
from rows19 and18 reduce to coprime polynomials with both
degrees 2 and 4 preserved at p=65537, r=49736, b=52812.
This makes the exact resultant nonzero. No leading common q
is possible at that center.

The true W-singular cubic in both projections remains to
justify. The exact two-variable normal ideal memberships of
114 persist coefficientwise after J homogenization. Thus
W,P_h,Q_h vanish to order at least twice the minimum b/r
normal order, so a pole needs the s0_h normal quadratic to
vanish simultaneously with the two high quadratics. In the
finite b/r normal-ratio chart, exact elimination over the
original cubic field then norm to Q gives an irreducible
degree-six support in the actual q coordinate. Its weighted
pole contribution is even. The pure-r direction is excluded
by constant joint norm gcd. No auxiliary z cover is counted.

Thus the entire J-only chart is even or excluded, with
b,r,q integral. This does not treat other poles or global B
parity. The proof uses exact computational algebra, not Lean.
