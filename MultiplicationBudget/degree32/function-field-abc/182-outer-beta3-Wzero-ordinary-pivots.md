# 182. Ordinary alternate odd-inverse charts at W=0 do not have outer poles
On the β=3α p1 active first-layer region retain W=0, one of the alternate odd pivots of 91–93, and the completed low determinant of that chart as a unit. Use g=h or g=k as the free odd input. At unequal q/t rates assume that the leading high17 slope in g is nonzero; at the tied rate assume instead its t slope is nonzero. Also assume the leading high18 slope in s after that inversion is nonzero. Then no original place has an outer q or t pole in this subchart.

Reconstruct the alternative low chart exactly, without q,t. Use the raw combination H15+tH23 before clearing denominators, and apply the coefficientwise high limits of 172–173. The two alternate odd pivots use the same proof.

* At unequal rates recover g from high17, then s from high18. If t has a pole and q is integral, eliminate q with the high19/23 resultant. The remaining necessary equations, together with W=0, are polynomials in b,r with constant collective gcd. Hence b,r, and the reconstructed g,s, are algebraic.
* At the tied rate recover t/q³ from high17 and s from high18. The two g resultants of high19 with high23 and high15, together with W=0, again have constant collective gcd in b,r. At any such algebraic b,r, to leave g free every coefficient of all three equations in g must vanish. Their nonzero b-resultants against W have constant gcd in r, so this is impossible. Thus g and s are also algebraic here.

The replay verifies both statements over Q, including that the τ coefficient of the reconstructed frozen equation is invertible after adjoining precisely the guards and the nonzero numerator of s. Therefore generic τ cannot equal its algebraic forced value. The exact checks use both free-h/free-k versions and all four rate types. Run `bash replay-outer-beta3-Wzero.sh` to reproduce them.

This result does not cover loss of the alternate odd or completed low pivots, loss of the above high pivots, inactive feedback, p0 or other first-layer scales. Global B parity and d(6) remain open.
