# 256. The first small even slots are tied, and t is delayed

Keep the remaining bounded strict low-e all-zero
stratum of 255. Use actual normalized p=d4,b=d12,
r=d8, a=d2,l=d6 and `μ=min(v(p),v(b),2e)>0`.
Then q and t both have order strictly greater
than μ. Modulo terms of order >μ,
`l/a ≡ (4/13)p−(22/39)a²`,
`b/r ≡ (177/104)p−(181/208)a²`.
In particular when μ<2e, p and b have the same
order μ and their intrinsic ratio b/(rp) reduces
to 177/104. The two orders of p,b cannot both
be strictly larger than 2e. These are necessary
conditions, not a parity or exclusion statement.

Insert the corrected full-quartic odd baseline of
255, including −17a²Y3/72 in d7 and −11a³Y3/24
in d9. All remaining errors in d3,d7,d11 exceed
3+2e; in d9 the error exceeds 3+3e. Give p,b
lower order μ and l order e+μ (255).
The replay checks the affine monomial bounds on
(0,0),(2/3,0),(2/3,4/3) for (e,μ), before any
residue specialization. In H19 the q term of this
baseline has order strictly above 3+3e+μ because
v(q)>μ. The constant term, modulo higher order,
is
`Y3(−2a³p/3+13a²l/6+11a⁵/9)`.
The exact derivatives in d3,d7,d11 have order
at least e+μ, including any q factor; the d9
derivative has order at least μ. Thus all errors
are strictly above the readout order, and so are
the terms nonlinear in two such errors. This yields
the first linear equation in l/a and b/r after
division by Y3 a³.

Use exact low R10 at order e+μ, strictly below its
order 2+2e from 255. The even linear terms of this
order are −3r²l+10ar²p−16ar b/3. They are read
with d10=ar/3 modulo higher order in its coefficient
multipliers; all missed p,b products are higher.
The cubic-even term at order 3e, relevant if μ=2e,
is −19a³r²/3. The replay computes these responses by
monic division; the frozen even input at order two
and terms with two odd inputs are later. Divide by
ar² and solve jointly with H19 to get the displayed
two congruences. If p,b both exceeded 2e, the
second congruence at μ=2e would have nonzero
right side −181a²/208, impossible.

In H17, after the same corrected baseline, the
coefficient of t has order 3+2e with initial
−13a²Y3/12. Errors are higher by 255 and integrality.
The t-free constant coefficient is strictly above
3+2e+μ by the exact box; the q-dependent baseline
terms are strictly above it after using the strict
q lag. Derivatives of the t-free part in d3,d7,d11
have order at least μ and in d9 at least μ−e,
counting q factors. Hence their residual errors
are strictly above 3+2e+μ, and again so are the
nonlinear errors. To cancel, the unit-leading t
coefficient therefore requires v(t)>μ.
No division by a vanishing slot is used.
