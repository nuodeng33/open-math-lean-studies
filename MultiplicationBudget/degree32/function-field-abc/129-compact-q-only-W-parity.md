# 129. Finish the W component of the q-only source pole

Continue 128. At the degree-25 z exception the leading s0
quadratic is zero, but row19's leading quadratic is nonzero
and exactly double over Q(z). Its J² coefficient is a unit
there, so reconstruct J_W from the ratio of the J and J²
coefficients of row19. This is the same rational graph as
the one from s0 (at the generic point of W the two quadratics
are proportional, earlier exact reduction). The alternative
ratio therefore extends the exact moving graph through this
center. Recompute the two binary normal quadratics at that
ratio: both J² coefficients and the resultant are nonzero
over Q(z), so the argument of 128 excludes the degree-25
center. The apparent binary failure was the old denominator.

At the true cubic center C(r)=3r³−6r²+9r−4, work over its
original field and use the original b,r deviations of 114.
The exact order-at-least-two ideal memberships in (b−b0,r−r0)
hold for every coefficient in q, hence stay true after
homogenizing with h=1/q. Each of W,P_h,Q_h therefore has
order at least 2k for the minimum deviation order k>0.
If both deviations vanish identically the branch is outside
the generic chart. A pole requires the leading homogeneous
normal quadratics of high19, high18, and s0_h all to vanish,
otherwise v(tau) is at least 2k. To get the correct quadratics,
take the exact coefficient of q^2, q^4, q^1 respectively in
the recorded original normal quadratics (h=0).

With finite normal ratio, pairwise exact elimination
followed by norm from the original cubic gives a nonzero
common support: a single irreducible degree-six polynomial
in the original J coordinate (multiplicity four). Thus
any actual qualifying residue contains an even-degree
field. The pure-r normal direction has constant gcd of
its norm constraints and does not occur. This avoids
counting the auxiliary degree-six z cover at the singularity.

Together with 128, the entire W component in the q-only
chart is now even or excluded. Not yet settled: finite
rank/inverse exceptions on (6,11), residual intersections
off these projected curves, other single poles and all
simultaneous poles. Exact algebra, not Lean.
