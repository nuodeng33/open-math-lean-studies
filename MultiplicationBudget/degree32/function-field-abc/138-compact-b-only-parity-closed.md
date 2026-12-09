# 138. Finish the b-only source pole, including the unit-q J-small corner

Continue 137 with q a unit and d=min(a,y). The necessary
centers for d=1 or d in (1/2,1) have q=27/80.

* d=1: use h=1/b, R=(r−2/3)/h and Y=J/h² integral.
  On the necessary leading locus q=27/80, s0 solves
  Y=3R/4−11/270 with unit q pivot. The entire exact
  homogenized system lies in (s0,C0). Leading substitution
  verifies the guard and the two high normal rows in q,Y
  have nonzero determinant independent of R. Hence the
  genuine chart is excluded on this locus.
* 1/2<d<1: put u=r−2/3, v=h/u, A=bJ/u, X=q. Now u/v
  has positive valuation. Substitute u=wv after clearing
  Laurent monomials and remove a common v from each high
  where present. At A=3/4,X=27/80,w=v=0, the exact high18
  factors have one unit factor and a linear-X pivot with
  nonzero coefficient. Eliminate X using the latter.
  The normalized eliminants from high19 and s0 have a gcd
  vanishing at the center, and their high19 quotient
  by the gcd is a unit there. Thus the actual equations
  force s0 identically zero.
* d=1/2: put u=r−2/3, C=h/u² a unit, A=bJ/u and X=q.
  The residue relation is A=3/4 and
  (400 C+7776)X−135 C=0, with 400 C+7776 a unit. The
  exact high18 equation factors into a linear-X core
  and an exact cubic-X factor, and a genuine branch must
  annihilate one of them.

  If the linear core vanishes, its X pivot is a unit.
  Substitute that X into high19 and s0. The exact gcd
  vanishes at the center; the high19 residual quotient
  can vanish only on 32075 C²+3615840 C+60466176.
  Its discriminant 5316488524800 is nonsquare. Therefore
  either the actual residue degree is even, or s0 is
  identically zero by the local gcd pullback.

  If the cubic factor vanishes, its leading X relation is
  16X³−40X²+35X−10=0. First eliminate A from high19 and
  high15, then eliminate X with the exact cubic factor.
  After removing u powers the first exact C coefficient
  is supported on C=0 (impossible) and the simple cubic
  1702925 C³+170002800 C²+5498642880 C+58773123072.
  Repeat eliminating A from high19 and s0, then X with
  the same cubic. The two normalized C/u norms have a
  common factor whose u=0 specialization contains the
  C cubic, and the quotient of the first norm by it has
  no C cubic. Thus the second norm vanishes on any
  actual branch. This is not by itself sufficient to
  equate a projected root to the one on the branch.
  The exact leading X³ coefficient of the cubic factor
  is a unit, and the A² coefficient of high19 is a
  nonzero constant multiple of X at u=0. Hence both
  eliminated roots can be taken finite and integral;
  roots of the cubic all have nonzero residues. The
  s0 leading form X(4A−3) forces A=3/4, then high19
  forces the unique X residue from the displayed C
  relation. The X derivative of the cubic at that
  residue and the A derivative of high19 at A=3/4
  are nonzero; the latter is checked by exact resultant
  gcd with the cubic. Hensel uniqueness in a common
  complete valued extension therefore gives the same
  A,X as on the actual branch. Its s0 is identically
  zero, excluding it from the genuine source chart.

Together with 133–137 this settles odd parity for the
entire b-only coordinate pole in the original ordinary
projection when r,J,q are integral. Exact zero J or q
corresponds to omitting their positive-power terms,
equivalently the infinite-order ends of the preceding
weight comparisons; it is either in the integral
scaled chart or in the same excluded corner end cases.
Thus all four individually nonintegral coordinate cases
are accounted for, but simultaneous coordinate poles
and other source strata remain open. Overall B parity
and d(6) are not yet known. Exact algebra, not Lean.
