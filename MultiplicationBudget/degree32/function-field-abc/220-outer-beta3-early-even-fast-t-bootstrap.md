# 220. A valuation bootstrap for slower q poles at small early order

Keep 206's corrected active early-even p0/r-unit faster-t
profile, with later odd inputs and J0 a unit. Let 0<γ=−v(q)<e,
0<e≤2/3, and δ=v(t/q³). The original equations have no place if
`δ ≤ −2(e−γ)`. This handles strictly faster t poles with q
slower than the lower bound of 217. It does not require the
generic order-five coefficient to be nonzero.

Write M=v(m)>3, as follows already from A0 and S=λm+Δ as in
219. Here and below an identically zero quantity has infinite
valuation. Remove T17 from the q² coefficient of H17:
`Q17=[q²]H17+(20/3)T17`. The exact polynomial Q17 has no
d7 or d9; its constant term in m has order ≥3+2e and all
other coefficients in m are integral (endpoint checks). The
coefficient of T17 in H17/q³ is ρ−20/(3q), of order δ
since δ<0<γ. The remaining q² contribution has lower bound
min(M,3+2e)+γ; the q and constant terms give at least 3+2γ
and 3+3γ. The cubic coefficient is −8m. As γ<e, this gives
`v(T17) ≥ min(M,3+2γ)−δ ≥ min(M,3+2e)`.

The exact B0 removal of 215 and the stronger constant bound
3+3e proved in this replay yield
`v(B0/q) ≥ min(3+3e+γ,M+e+γ)`.
Indeed c7 and the m-linear coefficient have order at least e,
higher powers of m have order greater than six, and
1+c9/q is a unit. Feed this estimate back into
(q−2d4)S=Ξ0+B0/q, where v(Ξ0)=3+3e, and then solve for
m in S=λm+Δ. This gives
`M ≥ min(5−e,3+2e+γ,M+2γ)`.
Since γ>0, the last entry can be dropped: if M were below both
other entries, all entries would exceed M. Thus M>3+2e−γ,
using e≤2/3. This step avoids an assumption that a lower bound
on m from the q-leading H23 row is already optimal.

The improved M and T17 show both B0/q and [q²]R/q are
strictly above 3+3e, using the Z2 removal and its constant
bound 3+3e for the second quantity. The exact affine identity
now makes S have order 3+3e+γ; the t slope of R consequently
has the nonzero initial term −5d2³Y3 at order 3+3e. In
R/q³ this term times ρ has order ≤3+e+2γ<3+3e≤5.
The q³ term has order at least 5 by (64Δ−44S)/5. The q term
after division is strictly above 3+e+2γ by 217's cancellation;
the constant term is at least 3+e+3γ, also strictly higher.
Thus there is a unique leading term, which is impossible.

Run the 220 replay for the exact polynomial bounds. Smaller
t gaps, integral q, and the corresponding slow tied places
are not covered, and no total parity claim is made.
