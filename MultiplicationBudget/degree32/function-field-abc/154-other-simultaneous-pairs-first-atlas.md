# 154. Extend the certified fan to the other simultaneous pole sectors

Reuse the full support and the exact hull certificates of 140.
For any two coordinates a cone can meet their strictly positive
weight quadrant iff a generator has both components positive,
or two generators (a,c),(b,d) have a,d>0 and ad>bc.
This is the elementary feasibility test in the two-dimensional
projection; a candidate in the cone can be moved into the
relative interior by a small positive sum of all generators.
The other-pair scan may keep cones overlapping the already
solved b,r sector, but discards cones with b,r positive
throughout their relative interiors. It is a safe superset.

After all three high initial supports are required to have
ties, 26 distinct cones survive this scan, ignoring overlap
between different pairs. Of these three have nonpositive
upper tau bound and monomial s0. For the other 23, the
saturated Smith-normal-form torus equations use the three
high rows, s0 when necessary, and the exact original guard
minor supports without the b,r-only pruning. Fifteen have
no solutions over characteristic zero by monomial, gcd or
rational torus Gröbner checks. Eight distinct descriptions
remain (IDs 11,12,13,14,18,19,21,22 in the independently
sorted new list). One of them hit the solver cap; nothing
is asserted for its root support. The first six other
descriptions with even raw numerator exponents may still
have cancellation; none were closed by the bare exponent
test. This is exact necessary pruning, not branch lifting.

Work next on the shared bJ rate plateaus in seven cells,
and the separate J,q poles with b,r units (cell 22).
