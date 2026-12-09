# 217. Widen the faster-t exclusion to slower q-poles

Keep the corrected 206 early-even active p0/r-unit chart with later
odd inputs and J0 a unit. Let 0<e<2, γ=−v(q), ρ=t/q³.
The exact equations have no place if
`γ≥e,quad γ>3e−2,quad v(ρ)<min(0,2−3e)`.
In particular for 0<e≤2/3 this allows any strictly faster t-pole
with γ≥e, rather than the γ≥2e of 211. For 2/3<e<1 it also
allows γ≥e provided t has the displayed larger gap. This is
not the withdrawn unrestricted exclusion of 206.

The common initial cancellations in 216 hold on the corrected
fast-t profile: it has p=k=0, h=3U/8, rU=8J0 and l=v=0
(the latter v is an input coefficient). The 217 replay checks
the specializations directly, including the lower q coefficients.
The resulting inequalities are v(S)>e+3+γ and
v(m)≥min(5−e,3+γ)>3, with m strictly above 3+γ when
3+e+γ<5. Dividing H17 by q³, the expression for ρ T17 bounds
v(T17) by the same lower bound, with the same strictness; the
negative valuation of ρ in fact increases the bound after
dividing, and is not required for this step.

Use the exact B0 and q² removals of 215. The constants in the
remainders have order ≥min(5,3+2e), strictly above 3+2e
when e<1. The strict inequality follows from 215 on e<2/3
and interpolation from the strict endpoint at 2/3 to the
weak endpoint at 1 in 216. The terms linear in m and those
in T17 gain at least e, and all higher terms in m have order
strictly above six. After division by q these estimates put
both B0/q and the q² contribution to R/q³ strictly above
3+3e. Indeed 5+γ>3+3e by hypothesis. The other potential
bound is 3+e+2γ≥3+3e; equality requires γ=e, hence e<1
by γ>3e−2, and the strict bound on m and T17 applies.
For the constant remainders equality similarly uses the strict
estimate for e<1. The B0 removal also uses the unit 1+c9/q.
The q coefficient of R cancels at e+3, so its normalized
contribution is >3+3e; the constant term is higher too.

By the exact affine elimination (q−2d4)S=Ξ0+B0/q of 211,
Ξ0 leads with 5d2³Y3 at 3+3e, so v(S)=3+3e+γ. The
t coefficient of R has initial term −5d2³Y3 through the
exact identity A0+B1=−Ξ−2B0/q and the residual estimate in 211.
The q-cubic coefficient is of order ≥min(5,3+3e+γ).
Therefore ρ[t]R has order strictly below both five and
3+3e and cannot cancel in R/q³. This gives the contradiction.

Run `./replay-outer-beta3-early-even-faster-t-slower-q.sh` and look
for the 217 marker. Slower γ, smaller t gaps, integral q, and
other input hierarchies remain open here.
