# 111. Complete the ordinary affine common-zero analysis

After 110 only the q19 linear-remainder loss on its common curve
C (bidegree 12,24) remained. Keep the stated source and projection
guards, in particular W and the quadratic frozen J0 coefficient
T2 nonzero. Denote the two alternative lifted linear remainders
by A_j J0+B_j for j=18,15. Their determinant
A_18 B_15−A_15 B_18 must vanish identically at any candidate
point, even when either coefficient is zero.

Factor the determinant exactly and omit factors dividing the
unit W*T2. The only excluded r-only leading factors are
3r−1, 3r−2 and 6r²−21r+13; they are checked separately below.
Taking the b-resultant of C with each remaining irreducible
b/r factor gives the following r-degrees (ignore multiplicities):
* bidegree (8,17): 248.
* bidegree (19,38): 137,1,2,28,55.
* bidegree (31,62): 271,2,28,1,55.

Even degrees already give even original residue. For the odd
cases use the additional necessary equations
T0*A_j²−T1*A_j*B_j+T2*B_j²=0 for both j. These identities follow
even when A_j=0 (then B_j=0 at a point). Joint b-gcd computation
uses exact effective degrees over the irreducible r field, a good
prime for the degree upper bound, and exact division after CRT.
At r137 and r271 the joint gcd is constant; at r55 it is
quadratic for both remaining determinant factors and all its
roots are on the exact W*T2 guard. No inference is made from
the resultant multiplicities.

The r-only quadratic 6r²−21r+13 is irreducible over Q, hence
even. Direct rational-fiber replay with the original determinant,
not a saturated projection, leaves only b=r=1/3 in the open
chart; r=2/3 gives constant b-gcd. At b=r=1/3 the exact original
necessary J0-gcd is (J0+3/2)², entirely vanishing on the product
of the original affine guards. No odd point survives.

Together 106–111 with 87 account for every affine common-zero
case when the source coordinates b,r,J0,q,t are integral and
W and the completed low determinant are units. By 86 no odd
pole of tau can arise there. Places where these original
source guards fail or the coordinates have poles, and unbounded
resonant charts, still require independent treatment.
