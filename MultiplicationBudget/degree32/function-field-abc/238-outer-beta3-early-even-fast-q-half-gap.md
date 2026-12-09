# 238. The corrected faster-q chart is empty for 0<δ<γ

Keep corrected 207's active early-even p0/r-unit, later-odd,
unit-J0 chart over generic frozen base 213. Let
γ=−v(q)>0 and δ=v(t/q³)>0. There is no place when δ<γ.
This closes that entire rate range, including the
previously insufficient estimate at γ=2δ. It does not
address δ≥γ, other supports, or global parity.

By 232 we can discard e+δ≥2 if δ<γ, since then γ≥2−e.
By 237 we can also discard 3e+2δ<2. Thus assume
e+δ<2 and 3e+2δ≥2. H18 gives f=v(d2)=e+δ as in 236,
so f>2/3. Use the exact affine feedback inequality of 237,
now with N=min(5,3+2e) and C=min(5,3+3f)=5. The proof
of that inequality is unchanged: the H17/R5 estimate of
223 uses this N on the whole interval, and the H17
coefficient ρ−20/(3q) has order δ because δ<γ.
Dropping the self-higher entry gives
`M≥min(5−f,3+2f+γ,N+3γ−2δ,5+2γ−f)=5−f`.
For the N term note also N+γ>5−f, from 3e+2δ≥2
and γ>δ if N=3+2e, and immediately if N=5.

In the same affine bound,
`v(D)≥5+γ−2δ` for D=B0/q=−B1.
Indeed this is a lower bound on the mixed term's order
after division, and the other terms gain at least as much
by f>2/3. It can be below five; replacing it by a strict
order-five bound would wrongly lose the slower q poles.
The exact affine equation then gives v(S)>5 since
v(Ξ0)=3+3f>5 and v(D)+γ≥5+2γ−2δ>5.
Thus M=5−f after all. The H17 feedback gives
v(T17)≥5−f−δ and the coupled low R5 bound
v(J)≥5−f−δ (using N≥5−f−δ).

The t coefficient in R/q³ is multiplied by ρ. In its
formula (3/4)(−2pS−Ξ0−2D)+Z, the terms other than D
have order >5, while ρ D has order ≥5+γ−δ>5.
For the lower fixed q powers use the removals of 223.
The q-linear and constant pieces gain at least 2γ after
division by q³. Their m-free remainders, of order
≥min(5,3+3e), then beat 5 because 3e+2δ≥2 and γ>δ;
their T17, J and m terms have coefficient orders ≥e
and also beat 5, as do their B1 terms.

For the q² piece we must use the actual f in two places.
Its T17 multiplier (20/3)(8d2−3Y2) has order f,
so that term after the gain γ has order at least
5+γ−δ>5. The Z2 remainder's m-free block depends only
on d2,p and frozen Y's, and has order ≥min(5,3+3f)=5
by the replay. Its coefficient linear in m has order ≥e
and gains γ, giving at least 5+γ−δ as well; higher powers
are integral and already above 5. This proves every
subcubic fixed contribution above five.

The q³ coefficient (64Δ−44S)/5 now has the unique
nonzero order-five term by 213, contradicting R=0.
The replay checks the sharper Z2 dependencies, exact
removal identity and the rate comparisons; no residue
extension or normalization by a root is used.
