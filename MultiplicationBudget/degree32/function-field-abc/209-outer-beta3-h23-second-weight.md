# 209. Untruncated affine elimination at the next early-even weight

After the exact high27 substitution, use the raw script coordinates
d2,d3,d4 and frozen Yj. Put m=8d3−3Y3, λ=−10d2+15Y2/4 and
Δ=7Y2Y3/12−2Y5/3. Write H23=A0+qS and H19=B0+qB1. Direct
coefficient extraction gives the exact slope S=λm+Δ. Set Ξ=B1−A0.
It is independent of d7,d9 and has degree three in m. The exact pair of
equations implies qS=Ξ+B0/q at a q-pole. This follows by subtracting
q H23 from H19 before any initial-form calculation.

Apply this in the tied early-even p0/r-unit profile of 208. Write
e=v(d2)∈(0,2) and γ=−v(q)>0. Here d4 has strictly positive order,
v(Yj)≥j, and v(λ)=e. That profile cancels the first coefficient
of A0 and B0 at e+3: A0 starts with 2(Ul−3ak−3hl+v)
(in 208's notation v is the scaled d9 coefficient), and B0 starts
with −6kl. Thus v(S)>e+3+γ and v(B0/q)>e+3+γ.
If γ≥2−e, then v(S)>5, so m is congruent to −Δ/λ modulo terms
of order strictly greater than 5−e. If Δ has order five, this
in particular fixes the first nonzero m coefficient.

There is a more precise statement when e<2/3 and γ≥2−e.
The exact coefficient certificate shows that
Ξ = 5d2³Y3 + E + m L − 5m³/64 with v(E)≥5 and v(L)>e.
At the tied profile v(Y3)=3 since rU=8J0 with both r,J0 units
at their stated orders. The displayed order bound on S gives
v(m)≥5−e, so v(mL)>5 and v(m³)>5. The Ξ term 5d2³Y3 therefore uniquely
dominates at 3+3e<5, while B0/q has order >5. Consequently
v(S)=3+3e+γ and v(m+Δ/λ)=3+2e+γ. Its initial coefficient is
determined by the exact leading relation qλ(m+Δ/λ)∼5d2³Y3.
This uses no assumption that Δ is nonzero.

This fixes the next deviation in a specified rate cone, not a
contradiction or a solution of the fibre. A next test is to insert
this forced correction into the other exact rows. Run
`./replay-outer-beta3-h23-second-weight.sh` and check the 209 lines.
