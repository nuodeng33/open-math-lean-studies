# 226. Delayed small q,p and the square class of affine pivot loss

In corrected faster-t chart 206 (active, later odd inputs, unit
J0, and r a unit), suppose q and p both have positive order
(allowing either to be zero), and t has a pole. Let
μ=min(v(q),v(p)). For 0<e≤2/3 with μ≥2e the original
equations have no place. Independently, at finite μ<e+2
any cancellation in the affine determinant at its first
possible order 2μ forces an even residue field degree over
the rational generic frozen base. This second conclusion
applies only to the pivot-loss subchart and only over a base
where 3 is nonsquare; it is not a claim that the determinant
must cancel.

Define D=−B1, not B0/q, so no division by q occurs.
The exact H19 equation makes B0=qD, and the two affine
identities become
`(q+c9)D = c7 T17+B*+p²S/2`,
`(q−2p)S = Ξ0+D`, with B*=B−p²S/2.
Eliminating D gives
`F S=(q+c9)Ξ0+c7 T17+B*`,
where if C=d2 Y2−Y2²+Y4 then
`F=(q+c9)(q−2p)−p²/2
  = q²−3pq+3p²/2+C(q−2p)`.
The same substitution into the t coefficient gives the
holomorphic, denominator-free identity
`[t]R=(3/4)Ξ0+Z−(3/2)(q−p)S`.

For μ≥2e and e≤2/3, v(m)>3 by 206 and
v(S)=v(λm+Δ)>3+e. Thus (q−p)S lies strictly above
3+3e. By the exact leads of 211, the t coefficient now
leads with +(5/2)d2³Y3, of order 3+3e. The sign and
coefficient differ from the q-pole locus. In the entire
constant-in-t part of R each monomial has order at least
3+3e, using the original boxes from 210 but assigning
q and p weight 2e; this is checked term by term at e=0 and
2/3. Multiplication by the t pole gives a unique leading
term and the desired contradiction, even if q=0 or p=0.
No generic nonzero Δ is needed for this exclusion.

For finite μ<e+2, v(C)≥e+2, so C(q−2p) is strictly above
2μ. If v(p) and v(q) differ then the quadratic has a
unique leading term, namely q² or 3p²/2. Thus pivot
loss means v(q)=v(p)=μ and α=res(q/p) satisfies
α²−3α+3/2=0. In the original chart q and p both use the
same weight-four scale, so q/p is q_original/D8, an
element of the original valued field. In particular
(2α−3)²=3 holds in the original residue field; no root
of a scaling coordinate has been adjoined. Over the
purely transcendental frozen field over Q, 3 is nonsquare
since Q is algebraically closed in a purely transcendental
extension. More generally state the result over any base
where 3 is nonsquare. A finite residue extension containing
this quadratic subfield has even degree by the tower law.
On remaining odd-degree points in this range v(F)=2μ.

The cutoff for the square-class conclusion matters.
When μ=e+2 and C has this order, normalize p,q by C.
The resulting determinant conic
(Q−P+1)(Q−2P)−P²/2=0 has the rational point
P=Q=−2, so this leading condition alone cannot force a
quadratic field extension there. This is a boundary of
the determinant argument, not an original circuit lift.

Run the 226 replay for the polynomial identities and
valuation-box certificate. Earlier noncancelling pivots,
e>2/3, and overall B parity are not resolved here.
