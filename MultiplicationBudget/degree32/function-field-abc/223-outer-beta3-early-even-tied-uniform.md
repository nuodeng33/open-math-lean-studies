# 223. A uniform low/high bootstrap removes the tied q-speed cutoff

Keep the corrected active early-even p0/r-unit conditions of
206/208, later odd inputs, and J0 a unit. Let 0<e<2, let q
have any pole γ>0, and let ρ=t/q³. Over the generic frozen
base of 213 a tied place can survive only at e=2/3, with the
two necessary equations of 214. On the faster-t side, every
q pole is impossible for 0<e≤2/3 (the generic nonzero
assumption on Δ is not needed on this faster-t interval).
This does not claim that the tied critical places lift or
contribute even degree.

Here J=8d11−d8 Y3, M=v(m)>3 from the affine row and initial
cancellation of A0 as in 219. Put N=min(5,3+2e) and
C=min(5,3+3e). The exact T17 baseline of 222 continues:
T17 differs from 3(d7−pY3/4) by terms of order at least
min(M,N). The original low R5 linearization of 222 has error
order ≥3+2e on the full 0<e<2 interval. The same class
argument applies: the next direct frozen class-3 term has
order seven, frozen class-2 data have order ≥2>e, and a
frozen class-zero perturbation times an odd factor has order
≥7. All other contributions are controlled by 3+2e as in
222. Since its J coefficient is a unit this gives
`v(J) ≥ min(M,v(T17),N)`.

The crucial improvement is to use this bound back in exact H17
before estimating the other high rows. With d3=3Y3/8 and
d7=pY3/4, the q coefficient of H17 is −J/4 up to order
≥N, and the constant coefficient is of order ≥N. Corrections
from the actual d3,d7 therefore have order ≥min(M,v(T17),N),
as the coefficients are integral. The q² coefficient is
−(20/3)T17 plus the Q17 of 220, whose remainder has order
≥min(M,N); the q-cubic coefficient is −8m. In H17/q³,
the coefficient of T17 after that removal is ρ−20/(3q),
of order ≤0 on either the tied or faster-t side. All remaining
lower q contributions gain at least γ. Accordingly
`v(T17) ≥ min(M,min(M,v(T17),N)+γ)`.
A value v(T17)<min(M,N) would make the right hand side
strictly larger than v(T17). Thus T17 and J are both of
order ≥min(M,N), without a lower bound on γ except positivity.

All exact remainders B, Z2, the 221 q-linear removal after
subtracting 2d2 J, and the analogous constant-in-q removal
have m-free coefficients of order ≥C, linear coefficients
of order ≥e, and higher ones integral. Multipliers of B1 are
integral; multipliers of T17 have order ≥e. These are exact
polynomial bounds verified on the full interval in the replay.
As e+N≥C, the identity (1+c9/q)B0=c7 T17+B gives
`v(B0/q) ≥ min(C,M+e)+γ`. Using
(q−2d4)S=Ξ0+B0/q and S=λm+Δ now yields
`M ≥ min(5−e,C+γ−e,M+2γ)`.
Again the last, strictly self-higher term can be dropped,
so M+e+γ>C. In particular B0/q has order >C and S has
order >C. Every lower q-power of the constant-in-t part
of R/q³ is also strictly above C: apply the three removals,
use v(B1)=v(B0/q)>C, and account for at least γ gained in
dividing each term. The explicit term 2d2 J in the q-linear
removal obeys the same bound.

The q³ coefficient is (64Δ−44S)/5. The t slope is
(3/4)(−2d4 S−Ξ0−2B0/q)+Z, equal to −5d2³Y3 modulo
order >C. If e<2/3 its first order is C<5; a unit or pole
ρ gives the unique leading term, contradiction. If e>2/3
and ρ is a unit, the nonzero order-five frozen term is
uniquely leading, again a contradiction. If e=2/3, a pole
ρ is impossible; a unit ρ must satisfy the scalar balance
64Δ_0/5−5θUW=0. The other equation in 214,
3θbr²+48b²+36r³=0, is from the original leading support and
does not involve γ. This completes the stated rate claim.

The replay checks polynomial coefficients, including the
constant term of R omitted by the cruder earlier bounds.
It does not cover integral q, faster-t e>2/3, other initial
supports, or global parity.
