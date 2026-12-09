# 211. Exact next-weight contradiction for a faster t-pole

In the corrected chart of 206 (p=0, r and the active tilt and J0
units, odd inputs at least order three, class-two minimum e in (0,2)),
let q also have a pole, let γ=−v(q), and put ρ=t/q³. Then the place
is impossible if
[
  γge 2e,qquad v(ρ)<min(0,2-3e).
]
In particular when e≤2/3, any strictly faster t-pole is excluded
under this q bound. This is a narrower, higher-order result than the
withdrawn unrestricted claim in 206.

Use the exact quantities from 209–210. On 206's corrected profile,
a is a unit at its order e, and l=k=v=0 at their specified initial
weights (here v as an input coefficient, not the valuation).
Moreover rh=3J0 and rU=8J0, so h=3U/8. These are the same
cancellations needed for A0, B0 and the q² coefficient of R:
all are strictly above e+3. Here R is the same untruncated
combination H15−(4d2−Y2)H17−(4d3−Y3)H18 as in 210.

The exact slope identity S=λm+Δ gives v(m)>3: λ has order e,
Δ has order at least five, and S=−A0/q has order >e+3+γ.
Write Ξ0=Ξ−2d4 S. The affine elimination of 209 then gives
((q-2d4)S=Ξ0+B0/q). The factor q−2d4 has the same order
as q, since d4 is integral. The replay checks that Ξ0 has
unique initial term (5d2³Y3) at order (3+3e) for every
(0<e<2) when (v(m)>3). The remaining constant terms
are above (3+3e) by affine endpoint weights, the m coefficient
has weight ≥3e, and there is only a constant multiple of m³ left.
Since (v(B0/q)>e+3+γ≥3+3e), it follows that
(v(S)=3+3e+γ) and also that Ξ has the same leading term as Ξ0.

Similarly, the residual ([t]R-(3/4)(A0+B1)) has initial
term (-(5/4)d2³Y3) by the same endpoint bounds. By the exact
identity (A0+B1=-Ξ-2B0/q), the full t coefficient has
initial term (-5d2³Y3), nonzero because Y3 has exact order
three through rU=8J0.

In R/q³ the constant-in-t q-cubic coefficient is
`(64Δ−44S)/5`, of order at least min(5,3+3e+γ).
The remaining q-powers have orders >3+3e by the q² cancellation
and γ≥2e. The term ρ[t]R has order (v(ρ)+3+3e),
strictly below both five and (3+3e), so it cannot cancel.
This proves the scoped contradiction.

Run `./replay-outer-beta3-early-even-fast-t-next.sh` and check the
211 marker. No claim covers slower q-poles, insufficiently fast
t for e>2/3, integral q, or global B parity.
