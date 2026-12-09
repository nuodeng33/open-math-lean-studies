# 215. Small-e tied obstruction persists down to γ=e

Keep the active tied p0/r-unit, early-even and later-odd hypotheses of
208 and J0≠0. For 0<e<2/3, the obstruction in 210 extends from
γ≥2e to γ≥e. Only e≤γ<2e is new. No generic frozen order-five
unit assumption beyond the 208 profile is needed.

That profile still gives v(A0)>e+3. From S=−A0/q=λm+Δ,
v(λ)=e and 3+e+γ<5, hence v(m)>3+γ. Write T17 for the exact
t coefficient of H17. Its q-cubic coefficient is −8m. At weight
three the q² coefficient vanishes (p=k=0), and the other two
coefficients have order at least three. Divide H17 by q³. Since
ρ=t/q³ is a unit, this gives v(T17)>3+γ.

Let B0,B1 be the affine row H19. The replay eliminates d9, then
d7, exactly in B0 by subtracting c9 B1 and c7 T17, respectively.
It checks c9 integral, c7 of order ≥e and the remaining
polynomial in m of order >3+2e: its constant part is above
3+2e for 0<e<2/3, its m-linear coefficient has order ≥e, and its
higher m coefficients are integral. These bounds are verified
with affine endpoint weights; d4 need only be integral. The exact
equation B1=−B0/q gives (1+c9/q)B0=c7 T17+remainder. The
left multiplier is a unit, so B0 has order >3+2e and B0/q
has order >3+3e.

For R of 210, subtract (20/3)(8d2−3Y2)T17 from [q²]R.
Its exact residual has the same three weight bounds just used
for B0; consequently [q²]R has order >3+2e.
Also [q]R cancels at e+3 on 208's profile, a separate exact
check that uses rU=8J0. After dividing by q³, all q powers
below three (and not involving t) are strictly above 3+3e.

Finally the untruncated identity of 211 now implies v(S)=3+3e+γ:
the leading Ξ0 term is 5d2³Y3 and B0/q is higher.
Therefore the q³ coefficient (64Δ−44S)/5 is above 3+3e,
whereas the t coefficient has initial term −5d2³Y3 at 3+3e:
use A0+B1=−Ξ−2B0/q and the exact residual identity of 211,
valid since v(m)>3. This term stays nonzero after multiplying by
ρ, contradicting R/q³=0.

This does not cover γ<e, e≥2/3 at these slower rates, or global
B parity. Run `./replay-outer-beta3-early-even-tied-slower.sh`
and check its two 215 lines.
