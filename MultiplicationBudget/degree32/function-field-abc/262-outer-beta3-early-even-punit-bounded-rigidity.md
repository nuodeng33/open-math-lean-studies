# 262. Bounded p-unit determinant, zero t and two unit resonances

Keep the active later-odd early-even hypotheses and let p be a
unit, with q,t integral. Put p=1 in computations. We handle the
whole zero-t-residue chart and the intrinsic q/p values 1 and
1/2 for arbitrary t, as well as a=0 or l+2a=0. Each such place
either has even residue degree or has the unique leading odd
profile from 260. This does not infer parity from that profile.

Let H,K,J,V denote the differences from that profile. The
original order-e H18 linear equation E18=0 gives i in terms of
a,l when q is a unit, since its coefficient on i is −2q. The
baseline of each high row is zero, except corrected H15,
whose baseline is U E18/2, also zero. High H17 has coefficient
−2q on J, while H23 and H19 do not contain J. Thus use H17
to recover J, and combine corrected H15+4aH17 to remove J
identically. The resulting 3×3 matrix of high H23,H19 and the
combination on H,K,V has determinant 96 times
D=t S−25a(2a+l)(q−1)(2q−1), where
S=40a²q²−90a²q+42a²+15alq−3al+3l².
This determinant is calculated after substituting the exact
leading H18 relation, not by discarding a possibly small term.

If D is nonzero, all differences vanish. A unit q never has
the pure-i direction, since E18 then forces i=0. For t a unit,
q=1 gives D/t=−8a²+12al+3l², and q=1/2 gives
2D/t=14a²+9al+6l². Their vanishing forces a to be nonzero
and the original ratio l/(pa) to lie in a quadratic extension
of the generic frozen field (discriminants 240 and −255).
For a=0, t a unit, D=3l²t is nonzero. For l=−2a, t a
unit, D=20a²t(2q²−6q+3); its zero again forces an
intrinsic quadratic in q/p.

For t residue zero and q a unit, only four factors of D can
vanish. At q=1 or 1/2, H17 and H23 express J,V by H,K
without a vanishing pivot, and E18 expresses i; the four low
difference rows and the remaining original high rows must
annihilate H,K. In either chart a=1 or a=0,l=1, the
maximal minors with the early even equations generate the
unit ideal, so H=K=0. At a=0 with l≠0, H19+(1−q)H23
forces K=−2H. A nonzero H would let us set H=1 after
normalizing l=1, but after recovering J,V the low and even
equations generate the unit ideal saturated by q. At
l=−2a with a≠0 the same high combination forces either
2q²−6q+3=0 (intrinsic quadratic, hence even) or H=0.
In the latter case the only candidate direction has K≠0; at
a=1, K=1 it again gives the unit ideal saturated by q.
The already treated q-zero chart of 261 completes the
bounded t-zero assertion.

Each degree assertion concerns an element of the original
residue field; we do not count the scale that normalizes p.
The replay uses exact rational ideal computations. The
unresolved leading locus has q,t nonzero, q≠1,1/2,
a(2a+l)≠0, and D=0. There one can use D to eliminate t
uniquely unless a previous factor vanishes. Higher-order
lifts and global parity remain open.
