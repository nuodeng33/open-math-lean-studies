# 210. A next-order contradiction in the small-e tied cone

The tied p=0/r-unit active chart of 208 with later odd inputs and J0
a unit has no place in the rate cone (0<e<2/3) and (gammage2e),
where (e=v(d2)) and (gamma=-v(q)), normalized by (v(η)).
No low pivot is inverted. Use the exact identities and initial-row
weight bounds of 209, not its stronger rate assumption (gammage2-e).

The H23/H19 leading constants cancel on the 208 profile, so
(v(S)>e+3+gammage3+3e) and (v(B0/q)>3+3e).
Since (v(Δ)ge5>3+3e) and (v(λ)=e), the exact
(S=λm+Δ) yields (v(m)>3+2e).
Thus the term (5d2³Y3) in Ξ is uniquely leading at (3+3e):
the leftover constant terms have order at least five,
the m-linear coefficient has order (>e), and the cubic in m
has still higher order. The coefficient is nonzero because
(rU=8J0) and the scaled (d2,Y3) are units.

Make the exact combination
`R=H15−(4d2−Y2)H17−(4d3−Y3)H18`, where H15 is the already
corrected high row. Its q-cubic coefficient is
((64Δ-44S)/5), of order (>3+3e). The raw lower q coefficients
have order at least (e+3), by the same exact weights as 205/206:
the multiplying factors have order ≥e and ≥3, respectively.
In addition the q² coefficient vanishes at weight (e+3) on the
actual 208 profile (p=k=0, h=3U/8), as checked directly.
After division by q³ all smaller q-powers are therefore above
(3+3e), including at (gamma=2e).

Write A0,B1 as in 209. Exact coefficient extraction gives
([t]R=(3/4)(A0+B1)-(5/4)d2³Y3+E), with (v(E)>3+3e)
in this cone: group the residual polynomial in (m).
Its other constant terms have order ≥5, its m-linear coefficient
has order (>e), and the coefficients of higher powers of m are
integral. Now (A0+B1=-Ξ-2B0/q) by the exact affine equations.
Therefore [t]R has nonzero initial term (-5d2³Y3).
As t/q³ is a unit, its contribution to R/q³ cannot cancel
any other term. This contradicts the original equations.

This does not cover the complementary tied rates, earlier odd inputs,
or global B parity. Run `./replay-outer-beta3-early-even-next-tie.sh`
and check its three 210 lines.
