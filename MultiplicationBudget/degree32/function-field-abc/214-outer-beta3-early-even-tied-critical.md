# 214. Strong tied poles force the critical class-two order e=2/3

Under 208's tied early-even p0/r-unit chart (active tilt, normalized J0
a unit at order three, all odd inputs at least order three), suppose
γ=−v(q)≥2e for e∈(0,2), and work over 213's generic centered base.
Then e must be 2/3, and the residual equations below are necessary.
This collapses a range of orders to one critical scale, not to emptiness.

The exact estimates of 211 apply to the tied initial profile without
assuming v(t/q³)<0: the cancellations require only p=k=0,
h=3U/8, v=Ul/8 (the input coefficient), and the initial equations
of 208. In particular v(m)>3, v(S)=3+3e+γ and the t slope of R
has nonzero initial term −5d2³Y3 at order 3+3e. After division
by q³, all smaller constant-in-t q powers are strictly above
3+3e by 210's q² cancellation and γ≥2e. The q-cubic
coefficient equals (64Δ−44S)/5, where Δ has exact order five
by 213. If e<2/3, the t term is uniquely leading as in 210.
If e>2/3, the q-cubic term instead uniquely leads at order five.
Both contradict the exact R equation. At e=2/3, the two genuinely
have equal order five.

At this critical order define W as the residue of d2³/η²,
with θ the unit residue of t/q³ and Δ_0 the residue of Δ/η⁵.
The field element W is defined intrinsically, without taking a
cube root of η. The R equation at order five forces
`(64/5)Δ_0 − 5 θ U W=0`. The H18 tie
3θl=64a and the even low rows from 205/208 force
`3θ b r² + 48 b² + 36 r³ = 0`. This second identity eliminates
l/a, a ratio of inputs of the same leading order, and does not
assume b≠0 to divide. It then implies b≠0 because r is a unit.

The displayed necessary equations do not give even residue
degree or eliminate the critical order. Slower ties γ<2e
and other input orders remain outside the argument. Run
`./replay-outer-beta3-early-even-tied-critical.sh`; its 214 case
checks the scalar reductions after replaying the exact high identities.
