# 196. The early class-three bound follows from low equations, up to an even locus
In the original centered quartic normalization at β=3α, assume η has positive valuation, the class-one inputs are O(η³), the class-two inputs are O(η²), and the two class-three inputs have positive valuation (so the leading divisor is quartic). The frozen normalized target coefficient of deficit j is O(η^j). We do **not** assume that the class-three inputs are already O(η⁵), nor that q,t are integral. Under these conditions either both class-three inputs are O(η⁵), or the original residue degree is even.

The first class-three slot is D7 in normalized coordinates. The **exact** high27 prefix of 69, after normalizing, expresses 3D7 as the sum of the frozen deficit-5 slot, the product of the class-one deficit-3 and class-two deficit-2 slots, and products of these with the frozen deficit-2 and deficit-3 slots. Every term is O(η⁵). Neither q nor t occurs. It follows also that the normalized C3 is O(η⁵), by the exact high27 readout identity.

Suppose the remaining D3 has positive valuation δ<5v(η). In the exact monic remainder equations R11=0, R7=0, R3=C3 R8, its sole terms of valuation δ are the linear changes in the quartic residual division; all factors from its interaction with further positive-order inputs have larger valuation. Terms not containing D3 can enter the class-three slots only from D7, a frozen class-three term, or a class-one/class-two combination, all O(η⁵). More formally the polynomial remainder map respects deficits modulo four. The smallest nonzero weights in classes one and two are 3 and 2, so every contribution to class three without a direct class-three input has weight at least 5. The three coefficients of the D3 linear term are respectively
[
2b+4p^3-6pr,quad -4bp-p^4+6p^2r-3r^2,quad
6bp^2-4br+p^5-4p^3r+3pr^2.
]
Division by D3 forces all three to vanish in the residue field.

* If p is a unit, pass to the original invariant p1 ratios. The first and third coefficients force b=3r−2 and 9r²−22r+11=0, irreducible quadratic over the purely transcendental frozen field. Thus the original residue degree is even. In particular that exception cannot contain the irreducible cubic residue of 83–84, so on the cubic one gets both order bounds without a bounded-q/t argument.
* If p vanishes and r is a unit, the second coefficient is −3r², a unit, contradicting δ<5v(η).
* If p=r=0 in the residue field, b is a unit and the first coefficient is 2b, also a contradiction.

Thus the β=3α η⁵ class-three assumption in the outer certificates may be replaced by positive order at odd-residue candidates, subject to the class-one and class-two bounds and the original quartic normal form. This does not handle an order-zero class-three input or lower class-one/class-two scales. It also does not by itself close the high equations on the cubic first-layer rank-loss chart. The exact polynomial coefficient checks are in `bash replay-outer-beta3-class-three-bound.sh`.
