# 228. The low-e faster-t chart is even without a rate-gap cutoff

Keep corrected 206's active early-even p0/r-unit chart, later
odd inputs, and unit J0. For 0<e≤2/3 every strictly faster-t
place has even residue degree over the rational generic
frozen field. The strictly faster condition is
v(t)<3 min(v(q),0); there is no further lower bound on its
gap. This settles the local parity question for this input
range on the specified support, not all faster-t places.

The q-pole case is empty by 223; q a unit is empty by 225.
For q of positive valuation, set μ=min(v(q),v(p)).
The case μ≥2e is empty by 226. It remains to remove both
gap assumptions of 227 on 0<μ<2e. The pivot-loss subcase
is even by 226, so take v(F)=2μ. Write τ=v(t)<0, N=3+2e,
M=v(m)>3 and K=3+3e.

The exact H18 fixed part has order at least e+μ by 227.
Thus T18 has order ≥e+μ−τ. In T18 the terms other than
3d6 have order ≥e+μ, checked on the same weight triangle.
Consequently d6 itself has order ≥e+μ. This additional
gain in d6 is essential: the cruder estimate in 227
treated its order as only e.

Using this gain, substitute d3=(m+3Y3)/8,
d11=(J+d8Y3)/8 and d7=pY3/4+K7 into the fixed part of
H17. In each q-power its term independent of m,J,K7,
including the q weight, has order ≥N+μ. For a monomial
of positive degree j in m,J,K7, its coefficient (including
the q weight) has order ≥μ−3(j−1). This is an exact
triangle check with d6 at weight e+μ. As in 223, low
R5 and the T17 baseline give
v(J),v(K7)≥min(M,v(T17),N), a number above three by
225's integral-q estimates. Hence the t equation implies
`v(T17)+τ ≥ μ+min(M,v(T17),N)`.
If v(T17)<μ+min(M,N)−τ then the right side is strictly
larger than the left, whether v(T17) is below min(M,N)
or not. We obtain the improved order
v(T17)≥μ+min(M,N)−τ.

The product c7 T17=−(2/3)T18 T17 now has order at least
e+2μ+min(M,N)−2τ. The 227 bootstrap for
F S=(q+c9)Ξ0+c7 T17+B* therefore goes through for every
τ<0: if M<3+2e−μ the product is strictly above the
order 2μ+M+e of the left side, and the other two terms
are higher by the unchanged triangle bounds. Thus
M≥3+2e−μ, and the mixed product is strictly above
K+μ. As in 227 this gives v(S)≥K−μ and
(q−p)S≡(q−p)²Ξ0/F modulo order >K.
Also B1=−D and D=(q−2p)S−Ξ0 give v(B1)≥K.

To improve the fixed part of R, use the three removals
of 223. The q³ term has order ≥K+2μ. In each of the q²
and q terms the m-linear and T17 coefficients have
order ≥e, and v(J)≥3+2e−μ; the factor q^j makes
each contribution of order ≥K for j≥1. For the
constant-in-q term, the replay strengthens the m-linear
and T17 coefficients to order ≥e+μ, making their
contributions at least K as well. All three remainders
have m-free part of order ≥K by 223; the multipliers
of B1 are integral and higher m terms are above six.
Therefore the entire fixed part of R has order ≥K
and cannot cancel a t contribution of order K+τ.

The order-K t slope must vanish. By 227's exact
numerator calculation this forces
(4 res(q/p)−3)²=−3 in the original residue field.
Together with the sqrt(3) pivot-loss case, this proves
the stated local parity. The proof generalizes to any
base on which both 3 and −3 are nonsquare.

Run the 228 replay for the stronger H18, H17 and R
coefficient bounds; the known critical and higher-e
boundary conditions and global parity remain open.
