# 264. Uniform next-order gap on the p-unit odd-degree support

Keep the active, later-odd, early-even chart with p a unit.
Let e∈(0,2) be the minimum order of d2,d6,d10. Work at an
original finite residue place of odd degree over the generic
frozen field. Include integral q,t and all three pole
comparisons of 260. Set
m=8d3−3Y3, K7=d7−pY3/4, J=8d11−d8Y3,
K9=d9−d6Y3/8. Then
\[
 \min(v(m),v(K7),v(J))\ge \min(3+2e,5-e),\qquad
 v(K9)\ge \min(3+3e,5).
\]
These are necessary correction-order bounds, not a proof
that the odd-degree places are absent.

Use the exact baseline d3=3Y3/8, d7=pY3/4,
d11=d8Y3/8, d9=d6Y3/8, while retaining the full values
of d2,d4,d6,d8,d10,d12 and the frozen coefficients.
The exact high27 prefix gives d5=d2Y3/4−d2 m/4
modulo order at least five; consequently the low and high
deviation of d5 below that order is already included in
the mixed linearization after eliminating d5.

In the absence of odd deviations, all coefficients of
H17 (as a polynomial in q,t) have valuation at least
min(3+2e,5). All coefficients of H23, H19 and
the corrected H15−Y3 H18/2 have valuation at least
min(3+3e,5). Here H15 already includes +tH23. The
replay checks these inequalities on each monomial at
the affine endpoints, before substituting any q,t residues.

For the low rows use R5−c5R8, R11,
R7−Y3 R10/4, and R3−c3R8−Y3(R6−c6R8)/8.
The exact baseline, by monic division, cancels the pure
odd weight-three term in the first and all mixed
weight-(3+e) terms in the other three. This is checked
symbolically in d4,d8,d12, not just their residue values.
For clarity, the quotient expansion first uses divisor
x¹²+d4 x⁸+d8 x⁴+d12 with arbitrary even coefficients,
then inserts class-two d2,d6,d10 and the odd baseline.
Terms at even degree two in the class-one row have
weight at least 3+2e. In the three class-three rows,
the next pure-baseline contribution requires three even
insertions, or a frozen weight at least five, or three
odd insertions. This gives the same mixed bound.
The exact equations set the low combinations to zero
except R7−Y3 R10/4, whose value has order at least five:
R7=0, and the tilted R9 equation implies v(R10)≥2.
Subtraction of multiples of R6/R10 does not change
the leading odd linearization: these even rows require
at least two odd inputs or a frozen odd coefficient for
a term involving an odd deviation, and the extra Y3
makes such orders at least nine before the deviation.

By 260 and 263 the differences have strictly higher
order than the leading profile because the place has odd
degree. If any violated the claimed gap, let
\[
 \lambda=\min(v(m)-3,v(K7)-3,v(J)-3,v(K9)-3-e)
 < \min(2e,2-e).
\]
Compare order 3+λ in the class-one rows and 3+e+λ in
the mixed rows, after dividing each high equation with
a pole by its highest surviving q,t weight. Terms of
the exact baseline are strictly above these thresholds.
Terms involving two deviations are above the threshold
by at least an additional λ at the relevant initial
weight. The only surviving terms are therefore the
homogeneous linearized equations on the four rescaled
differences (m/8,K7,J/8,K9), with the fourth shifted by e.
In corrected H15 the subtraction Y3 H18/2 does not alter
that matrix: the order-e H18 coefficients have no odd
terms, and every odd-containing monomial in them has
strictly higher order for 0<e<2.

If q,t are integral, these are the four low and four
high homogeneous rows used in 261–263. For q³ dominating
t use the q³ part of H17, for t dominating use the t
parts of H17 and corrected H15, and for tied poles use
the H17 tie and the q slopes of H23/H19. These, together
with the same low rows, are the homogeneous kernels
excluded at odd degree by 260. The leading even vector
still satisfies the original H18 condition for its
rate. Hence the rescaled vector must be zero, contrary
to the defining minimum λ. All comparisons use the
original valued field; no auxiliary normalization root
contributes to the degree count.

The replay also checks the linearity of the leading
odd systems reused from the earlier sections. The
bound enables a further coefficient comparison at
3+2e or 5−e. That comparison and global parity remain
open.
