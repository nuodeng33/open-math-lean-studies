# 224. The faster-t balance is uniform over all q poles

Retain 223's corrected active early-even p0/r-unit faster-t
hypotheses, including later odd inputs and unit J0, and the
generic frozen base of 213. If q has a pole of *any* order
γ>0 and δ=v(t/q³)<0, a place can survive only for
`2/3<e<2, δ=2−3e`, and must satisfy
`res(t d2³/(q³ η²))=64Δ_0/(25U)`.
This removes both lower bounds on γ in 218. It does not
exclude the equality locus or conclude parity.

The remaining task after 223 is e>2/3. Its bootstrap gives
M=v(m)≥5−e, S>5, and all lower q powers in R/q³ above
order five. Retain the negative order δ of the coefficient
ρ−20/(3q) when solving the H17 inequality:
`v(T17)+δ ≥ min(M,min(M,v(T17),N)+γ)` with N=min(5,3+2e).
If v(T17)<min(M,N)−δ, the right side exceeds v(T17)+δ,
whether v(T17) is below min(M,N) or not. Therefore
v(T17)≥5−e−δ. In H18/q³ all q coefficients have order
at least e before division by the positive gains 0,γ,2γ,3γ,
so T18=[t]H18 has order at least e−δ.

In the B0 removal, use the exact identity c7=−2T18/3.
It follows that c7 T17 has order at least 5−2δ. Also
B*=B−p²S/2 has order strictly above 3+3e when M≥5−e:
the replay evaluates every monomial of every coefficient in m
at the affine endpoints e=2/3 and e=2, with strict inequality
at one endpoint. No approximation of p=d4 is used.

For D=B0/q, the exact equations now read
`(q+c9)D = c7 T17+B*+p² S/2`,
`S=(Ξ0+D)/(q−2p)`.
After substituting S, the coefficient of D on the left
still has valuation −γ (q dominates both integral c9 and
p²/[2(q−2p)]). Thus
`v(D) ≥ min(5−2δ,3+3e)+γ`, using v(Ξ0)=3+3e.
Also v(S)≥min(3+3e,v(D))+γ. Hence the terms ρD and
ρ p S are strictly above min(5,δ+3+3e). The corrected t
slope after multiplying by ρ therefore agrees with
−5ρ d2³Y3 modulo order strictly above that minimum, by
the exact 210–211 identities. The q³ coefficient has
nonzero order-five initial term 64Δ/5; the lower q terms
from 223 are strictly above five.

If δ+3+3e<5 or >5 there is a unique leading term in R/q³,
a contradiction. Equality forces δ=2−3e, and taking the
order-five residue proves 218's balance for all γ>0.
No fractional uniformizer is needed.

The replay checks the mixed H18/H17 identity, the H18
coefficient bounds, and all the sharpened B* weights.
Integral q and other support cases are outside the claim.
