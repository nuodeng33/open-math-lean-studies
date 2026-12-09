# 216. Critical-order conclusion down to γ=e across the tied cone

Keep the active early-even p0/r-unit chart of 208 with later odd
inputs, J0 a unit, and work over the generic frozen base of 213.
Whenever t/q³ is a unit and γ=−v(q)≥e, the entire early-even
interval 0<e<2 reduces to e=2/3, with the same two necessary
residual relations as 214. Section 215 covers e<2/3. Here we
treat 2/3≤e<2 without the old bound γ≥2e.

Use the row removals and exact profile of 215. First S=−A0/q
has order >e+3+γ, Δ has order at least five, and λ has order e.
Hence v(m) is at least min(5−e,3+γ), strictly above 3, and is
strictly above 3+γ if 3+e+γ<5. As in 215, divide H17 by q³
and use its q² cancellation at weight three. Since t/q³ is
a unit, v(T17) is at least min(5−e,3+γ), and strictly above
3+γ when that value is the strictly smaller endpoint. In
particular at e=γ=2/3 it is strictly above 3+γ.

For both exact remainders used in 215 (after removing B1,T17
from B0 and removing T17 from the q² coefficient of R), the
constant part in m has order ≥min(5,3+2e) and is strictly above
13/3 when e=2/3. Their m-linear coefficients and the multiplier
of T17 in the B0 removal have order ≥e. Higher m coefficients
are integral. These claims are tested at e=2/3,1,2, including
the kink at one, not by extrapolating the earlier valuation bound.
They imply v(B0/q)>5 and v([q²]R/q)>5. Indeed the T17 and
m-linear terms gain at least min(5,3+e+γ) before division;
after the further gain γ this exceeds 5, with the strict
bound on T17 and m supplying the equality endpoint e=γ=2/3.
The constant remainders similarly gain γ and exceed five,
and the higher m terms already have order >6. The B0 removal
also has the unit 1+c9/q, as in 215. The q coefficient of R
cancels at e+3, and hence its normalized order after division
is >e+3+2γ≥5; the constant term is above five as well.

Now (q−2d4)S=Ξ0+B0/q from 211. If e>2/3 the right side has
order >5, since Ξ0 has initial 5d2³Y3 at order 3+3e. Thus
S has order >5, and Ξ and the t slope of R also have order
>5 by the corrected exact identities. The q-cubic term instead
has a nonzero coefficient at order five by 213, contradiction.
At e=2/3 only that q-cubic term and the t term can contribute
at order five. As in 214 they force
`(64/5)Δ_0−5θUW=0` and `3θ b r²+48b²+36r³=0`,
with W the residue of d2³/η² and θ the residue of t/q³.
These conditions do not prove nonexistence or even residue
degree at the critical order.

Run `./replay-outer-beta3-early-even-tied-critical-slower.sh` and check
its two 216 markers. This does not address slower ties γ<e,
other early input hierarchies, or global B parity.
