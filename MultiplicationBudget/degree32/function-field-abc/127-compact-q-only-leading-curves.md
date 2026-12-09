# 127. First q-only coordinate-pole reduction and generic guard exclusion

Suppose q alone has a pole with b,r,J integral. W is independent
of q and P,Q have q-degree at most one. As s0 has q-degree one,
its leading q coefficient must vanish at any center above a pole
of tau: otherwise v(s0)=v(q) makes v(W P Q/s0²) nonnegative.
The three high leading q coefficients must also vanish.

The pair J-resultants with the leading s0 coefficient have a
common projected curve, with exact factors of b/r bidegree (6,11)
and W=(2,5) (multiplicity four). Off those factors the residual
intersections are finite and still to check. On the first factor,
at a generic center the two leading constraints determine J by
a linear subresultant. Exact substitution checks all high leading
rows and the previously identified guard C0 vanish there; the
constant q coefficient of s0 is generically nonzero. On W the
s0-leading quadratic has a double root, and all high leading rows
vanish there; that center also has zero constant q coefficient of
s0, so the following argument does not apply to W.

Put h=1/q and multiply each equation by its appropriate q
homogenizing power. On the (6,11) curve the coefficient of h in
the homogenized s0 is a unit generically. Eliminating h with that
linear equation verifies exact divisibility by C0 for each high
row, after the unit denominators are cleared. The resulting high
rows lie locally in the ideal (homogenized s0,C0). The exact
reconstructed 2x2 normal minor of rows 19 and 18 in b,J is
nonzero on the curve. At its nonzero centers the pair of high
rows generates that ideal locally, forcing s0 to vanish
identically; such a branch is not in the generic chart.
This excludes the generic part of that curve, not its rank-loss
points. The W curve, finite inverse exceptions and off-component
intersections remain open. Exact algebra, not Lean.
