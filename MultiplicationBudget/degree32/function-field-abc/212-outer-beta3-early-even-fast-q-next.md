# 212. Strong faster q forces vanishing of a frozen coefficient

Keep the corrected early-even active p0/r-unit hypotheses of 207,
including normalized D1 a unit at order three and the later odd
orders. Let e∈(0,2), γ=−v(q), and δ=v(t/q³) (infinite for t=0).
If both γ and δ are at least 2−e, then the frozen order-five
coefficient must satisfy 7AU−8F=0. Equivalently, the cone is empty
when 7AU−8F is nonzero. This conclusion explicitly retains that
condition and does not claim the full earlier faster-q exclusion.

From corrected 207 the initial profile is a=p=k=0, h=3U/8,
v=Ul/8, with rU=8J0 (here v denotes an input coefficient, not
the valuation). Use R from 210. Exact coefficientwise expansion
at the affine weight e+3 shows that A0 and the t and q²
coefficients of R vanish at that weight on this profile. The
replay tests all frozen slots and the open-interval weights,
not simply the point e=1. The q and constant coefficients
have order at least e+3.

Thus S=−A0/q has order strictly above five, since γ≥2−e.
The q-cubic coefficient of R is exactly (64Δ−44S)/5 by 210,
where Δ=(7Y2Y3−8Y5)/12. Going to R/q³, the q² term is
strictly above five, the lower q terms are even higher, and
the t term has order >e+3+δ≥5. Consequently its order-five
coefficient is precisely 64/5 times that of Δ. The original
exact equations give R=0, proving the asserted frozen
constraint. This is valid also at γ=2−e or δ=2−e because
the first coefficients cancel in the relevant rows.

No inference is made on Δ of order >5, weaker poles, or
the whole fibre. Run `./replay-outer-beta3-early-even-fast-q-next.sh`
and check both 212 lines.
