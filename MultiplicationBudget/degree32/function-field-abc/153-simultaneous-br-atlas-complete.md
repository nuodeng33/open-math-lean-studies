# 153. Close the last original simultaneous b,r pole cell (134)

Use h=r/b with positive order. Its three saturated torus
characters x=b²/r³, y=J(b/r)³, z=q r/b are units, and the
original coordinates are b=1/(xh³), r=1/(xh²), J=yh³, q=z/h.
The exact h-Laurent leading degrees for W,P,Q are -10,-23,-23.
The first leading polynomial W is a monomial times 12x+1.
If all three coefficients are nonzero the numerator of
tau=cWPQ/s0² has order -56 v(h), even, in the original value
group. The case x=-1/12 in residue is closed by 146.

Put C=16x³z²-12xz+3. Off C and 12x+1, take the three shortest
necessary intrinsic rows F0,F1,F2. For each pair eliminate y,
drop the factors x,z,12x+1,C which are known units in residue,
and take the squarefree products of the remaining factors.
Each such reduced resultant must still vanish. Eliminating z
from two pairs and taking a univariate gcd gives the possible
x support written in the log. If the leading P or leading Q
vanished, further resultants with F0,F1,F2 reduce the common
univariate support to x alone, impossible on the torus. Thus
no numerator cancellation occurs off the stated two divisors.

On C use w=xz and x=(12w-3)/(16w²). The three F rows have the
common factor
L=512 w³(6w-1)y+96w³-480w²+222w-27.
If L is nonzero, dividing it out and taking the gcd of two
resultants in y leaves only w(4w-1)(4w²+36w-9) in support.
The first two roots violate the torus; the quadratic implies
x=-1/12, already closed. Thus L=0. It implies w≠1/6 since
its specialization there is -26/9. This gives the rational
residue graph in x,y over w.

At this graph the normalized S=s0 and T=old guard vanish.
Their Jacobian in x,y at fixed w differs from a rational unit
times 4w²-28w+7 only by powers of the already excluded factors.
The normalized original q slope is also nonzero outside that
quadratic and the excluded factors. The normalized H19,H18
Jacobian at fixed w has only the two further factors
64w⁴-4w+1 and 64w⁴-32w³+12w-3. The quadratic and both
quartics are irreducible over QQ (exact factorizations);
their roots in the original residue field force its degree
over the frozen field to be even. Here, as in the original
atlas, the fixed rational coefficients and the invariant
characters in the rational coefficient specialization are used;
the residue extension in this parity assertion is over QQ.

At the remaining places take the unique local S,T formal graph
with w a parameter and h positive, using the determinant unit.
The exact guard identities and the q slope unit force the high
equations there. The unit H19,H18 determinant makes every
actual branch coincide with it, contradicting s0 nonzero.
All operations were exact QQ arithmetic; no auxiliary residue
extension was used for the parity case.

This exhausts all 181 initial simultaneous b,r pole cells of
140, allowing arbitrary rates of J and q in that sector, at
an odd-degree residue place. It does not close simultaneous
poles of other coordinate pairs (when b,r are not both poles),
nor establish global B parity or d(6).
