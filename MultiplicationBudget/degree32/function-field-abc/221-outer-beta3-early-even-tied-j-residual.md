# 221. A required low-row residual on the slower tied profile

Use the active early-even tied p0/r-unit chart of 208 with later
odd inputs and J0 a unit. Let 0<e≤2/3, 2e/3≤γ<e, and ρ=t/q³
a unit. Write J=8d11−d8 Y3 (distinct from the leading coefficient
J0), and θ=res(ρ). Then the ratio
K=J/(q² d2² Y3) is integral and necessarily
`2 res(K) = 5θ − (64/5)res(Δ/(d2³Y3))`.
In particular when e<2/3 the second term vanishes and J must
have precisely order 3+2e−2γ, with a nonzero initial coefficient.
At e=2/3 its order may be higher if the right side vanishes.
These ratios use the original valued variables, not roots of η.

As in 219 we have M=v(m)>3. Apply 220's exact removal Q17
in H17/q³. Since ρ−20/(3q) is now a unit, this yields
v(T17)≥min(M,3+2γ). The constant bound on B and H19 equation
then give v(B0/q)≥min(3+3e+γ,M+e+γ,3+e+3γ). Feeding this
back through (q−2d4)S=Ξ0+B0/q and S=λm+Δ gives
M≥min(5−e,3+2e+γ,3+4γ,M+2γ), and the last entry can be
dropped. All remaining entries exceed 3+2e−γ. The same
strict bound holds for T17: only γ=2e/3 is an equality
candidate in the term 3+2γ, and on the tied profile [q]H17
cancels at order 3. The q² remainder has order at least
min(M,3+2e)+γ>3+2γ, and the constant term gains 3γ.

Consequently B0/q and [q²]R/q are strictly above 3+3e by
220's constant bounds and the exact removals. As in 220,
S has order 3+3e+γ and [t]R leads with −5d2³Y3.
The constant term of R/q³ is strictly above 3+3e:
its first weight e+3 cancels on this tied profile, and
e+3+3γ≥3+3e.

For [q]R, subtract c19 B1 then c17 T17, eliminating d9 and
d7 exactly. The multipliers have orders ≥0 and ≥e.
In the remaining polynomial in m the constant coefficient
is 2d2 J plus terms of order ≥3+3e, the m-linear coefficient
has order ≥e, and higher coefficients are integral. The replay
certifies these bounds on the entire interval by checking
monomial weights at the endpoints 0 and 2/3. Since B1=−B0/q
and T17 and M satisfy the strict bounds above, the q-linear
term in R/q³ is therefore 2d2 J/q² up to terms strictly
above 3+3e. All the other terms in R/q³ have order at least
3+3e, so K is integral. Taking the residue after dividing
by d2³Y3 now proves the equation, with q³ coefficient
(64Δ−44S)/5 and t coefficient as above.

This pins the first necessary correction to the frozen relation
rU=8J0. It is not an exclusion until a low-row argument shows
that correction is impossible, nor does it assert any lift or
total parity. Run the 221 replay for the exact coefficient checks.
