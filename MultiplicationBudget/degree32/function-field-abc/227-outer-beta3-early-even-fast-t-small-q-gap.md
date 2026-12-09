# 227. Small q, strong t gap: either square class 3 or square class −3

In the corrected active p0/r-unit faster-t chart of 206,
keep later odd inputs, unit J0, and 0<e≤2/3. Let
μ=min(v(q),v(p)) satisfy 0<μ<2e. If
`−v(t)>max(μ/2,2e−μ)`, then every such closed place over the
rational generic frozen field has even residue degree.
More generally this holds over any base on which both 3 and
−3 are nonsquare. The assertion is about the indicated strong
gap, not the full small-q chart.

Write τ=v(t)<0, K=3+3e, M=v(m)>3, N=min(5,3+2e),
and use the 226 affine determinant F. If F loses its lead,
226 already forces square class 3. Otherwise v(F)=2μ because
μ<2e<e+2. Use 225's coupled H17/R5 bound for integral q
to obtain v(T17)≥min(M,N)−τ (the proof did not require q
to be a unit). The exact fixed part of H18 has order ≥e+μ:
give q and p weight μ and use the triangle of
(0,0),(2/3,0),(2/3,4/3). Thus v(T18)≥e+μ−τ and the
mixed product c7 T17 has order ≥e+μ+min(M,N)−2τ.

On the same triangle, B*=B−p²S/2 has m-free term of
order >K+μ. For a term of degree j≥1 in m its coefficient
has order >e+2μ−3(j−1), so multiplying by m^j gives
order >M+e+2μ since M>3. The strict monomial tests remain
valid at e=2/3 since each monomial has strict gap at least
at one of the two upper vertices and 0<μ<2e.

If M<3+2e−μ then M<N and M<5−e, so v(S)=M+e.
In F S=(q+c9)Ξ0+c7 T17+B*, the first and last terms
have order strictly above 2μ+M+e; so does the mixed
product because −2τ>μ. This contradicts v(F S)=2μ+M+e.
Consequently M≥3+2e−μ. Substituting this back makes both
c7 T17 and B* strictly above K+μ. The exact affine equation,
with c9=−p+O(η^(e+2)), now gives
`(q−p)S ≡ (q−p)² Ξ0/F modulo order >K`.
This congruence remains valid if q−p has higher order.

By the denominator-free t slope of 226 and the 211 leads,
at order K it is therefore
`(5/2)d2³Y3 * (F−3(q−p)²)/F`.
The replay bounds the constant-in-t part of R below by
3+e+μ, strictly higher than K+τ by the second gap
condition. Thus the displayed t slope must cancel at
order K. The leading polynomial of its numerator is
−(4q²−6pq+3p²)/2, since C in 226 is of higher order.
Cancellation requires v(q)=v(p)=μ and
`(4 res(q/p)−3)²=−3`.
The ratio q/p descends to the original valued field as
in 226. This implies even residue degree by the tower
law, or emptiness if the residue field is formally real.

The replay verifies the weights and both quadratic reductions.
Weaker gaps and e>2/3 are not covered. No conclusion about
global B parity follows from this cone alone.
