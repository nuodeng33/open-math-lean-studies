# 202. Faster t-pole pins leading coefficients at intermediate odd order

Assume the normalization of 199 and p=1, with least class-one order σ
strictly between 1 and 3. Consider an odd-residue place where v(t)<0
and v(t)<3 min(v(q),0). This includes integral q. No upper or lower
pivot is assumed invertible. The conclusion below is a necessary
condition, not elimination of the place.

The first part of 199 strengthens here to class-three order at least
σ+2. Indeed the high27 prefix bounds D7 and C3 by min(5,σ+2)=σ+2.
For an order smaller than σ+2, only the linear D3 term could contribute
to the three class-three low rows: forcing has order 5, products
with a class-two slot have order at least σ+2, and cubic class-one
terms have order at least 3σ>σ+2. The three coefficients in 196 then
force the even-degree p=1 quadratic, contradicting odd residue.

Write a,l for the normalized order-2 coefficients of d2,d6 and A
for that of Y2; h,k are the order-σ coefficients of d3,d7, and
v is the order-(σ+2) coefficient of d9 in the raw high-row scripts.
Every coefficient of H17 has order at least σ, every coefficient of
H18 at least 2, and every coefficient of corrected H15 at least σ+2.
At the indicated orders the t slopes successively force
k=−2h (so h≠0), l=A−2a, and v=h(10a−4A). The strict rate inequality
ensures that all other q powers are of higher order in these rows.

With those substitutions the leading polynomials of H23 and H19 at
σ+2, before taking q to its limit, are respectively
`−10h(8a−3A)(q−1)` and `−5h(8a−3A)(2q−1)`. If q is integral the
two affine factors cannot both vanish. If q has a pole, use the
original H23 q coefficient of order σ+2 alone. In both cases
`a=3A/8, l=A/4, v=−Ah/4`. These identities use the exact high27
substitution and raw high coefficient recursion. The replay tests
the weights at the two endpoints σ=1,3, then keeps only monomials
whose weight equals the target identically in the open interval.
No approximation is multiplied by an unbounded q or t.

The r=−16 and cubic supports of 200 still survive at this first
coefficient level. Do not count them as excluded. Next look at
higher-order compatibility of this forced leading even input with
the exact low equations, and separately address σ=1 and tied rates.
Run `./replay-outer-beta3-early-t-pin.sh` with Python and SymPy.
