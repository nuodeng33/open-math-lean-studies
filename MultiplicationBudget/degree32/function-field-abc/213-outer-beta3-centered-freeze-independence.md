# 213. The 212 frozen relation is impossible over the generic longitudinal base

In the monic degree-32 target with independent coefficients y_j, the
original centering translates the variable by c=−y31/32. For the
centered coefficients z_j, the binomial expansion gives
`z_j = sum_(i≥j) binom(i,j)y_i c^(i−j)`, with y32=1.
In particular z31=0. The coefficients z30,z29 do not depend on y27,
while z27 has coefficient one in y27. Hence 7z30 z29−8z27 is
nonzero (its coefficient in y27 is −8). If centering is taken
as the starting coordinate system, the same assertion is immediate:
the remaining centered coefficients are independent. One may also
normalize a generic nonzero leading coefficient to one first.

The chart used in 81 and 212 freezes those centered high coefficients
and uses Y2=η² z30, Y3=η³ z29, Y5=η⁵ z27. The longitudinal parameter
is the degree-10 coefficient; varying it does not enter any of
z30,z29,z27. Every valuation at a closed point of the normalized
curve over the frozen coefficient field is trivial on that field:
each nonzero constant and its inverse belong to the local ring.
Thus constants embed in the residue field, and the displayed nonzero
combination cannot become zero after a residue extension or by
adjoining an auxiliary scale. Equivalently the coefficient
of η⁵ in Δ is a nonzero frozen element. This identifies the shifted
frozen quantity in 85 (F_raw−7AU/8), without requiring its
bounded first-layer hypotheses.

Consequently on the original generic longitudinal base the active
p=0/r-unit, later-odd, early-even strongly faster-q cone of 212 is
empty for γ≥2−e and δ≥2−e. This conclusion is for precisely the
input hypotheses of corrected 207/212. It does not remove a
specialized slice on 7z30 z29−8z27=0, cases with weaker relative
rates, or any other chart, and is not global parity.

Run `./replay-outer-beta3-centered-freeze-independence.sh` to
check the centering computation and scaling identity.
