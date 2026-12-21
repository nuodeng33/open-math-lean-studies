# Every high block admits simultaneous real division through A, B and C

Use real polynomials of the exact indicated degree. Put
$\Pi_j=\mathbb R[X]_{\le j}$, and write $\pi_D,\rho_D$ for ordinary
quotient and remainder on division by $D$. At each step a **high block**
is the target modulo $\Pi_{11}$. The word regular refers to an actual
invertible coefficient differential in the stated centered monic chart.
Input translation and scaling, and nonzero output scaling, restore
arbitrary targets. These operations transport the division identities
too, normalizing the divisor to be monic.

A distinction in the statement is important. A divisor may be
available in a lower real program for the **unmodified quotient**.
Even this does not make the target's remainder available for free.

## 1. Two simultaneous results for every target

**Theorem 1 (common completion).** Fix any real degree-44 polynomial $Y$.
There is a real analytic five-parameter family, depending on the high
block alone, of triples of distinct monic twelves $D_A,D_B,D_C$ and
one degree-44 polynomial $\widetilde Y$ with the following properties.

* $\widetilde Y-Y\in\Pi_{11}$. The completion $\widetilde Y$ has a
  regular true seven-product inverse in the dominant history.
* For each $i=A,B,C$, the unmodified quotient
  $Z_i=\pi_{D_i}Y=\pi_{D_i}\widetilde Y$ has a regular real six-product
  inverse of type $i$. The divisor $D_i$ is already in its four-product
  space. The residue of $\widetilde Y$ modulo $D_i$ has a representative
  in its five-product space. Thus all three types extend by
  one actual product to the
  **same** completion. The three programs may use different coefficients.
* Each individual map to $D_i$ has rank five. Near these solutions
  the six-product inverse of $Z_i$ can be varied analytically,
  and on the constructed family it continues to supply the indicated
  divisor.
* At each of these completions, in the fixed high block, each of the
  three extension images is locally a smooth hypersurface sheet. The
  sheets meet transversely, and their local intersection is the
  five-parameter family plus the four independent readouts on
  $E=\langle1,X,X^2,X^4\rangle$ in centered coordinates.
  This is a statement about chosen local sheets, not the whole
  inverse image of any one history.

**Theorem 2 (nested quotients).** Fix any real degree-56 polynomial $N$.
There is a real analytic five-parameter family of monic twelves $D$
of rank five such that $Y=\pi_D N$ has a regular real seven-product
inverse and $D$ lies in its four-product space. There is a completion
$\widetilde N-N\in\Pi_{11}$ with a regular eight-product inverse
of history 39 using that seven-product space and $D$. The completion
can again be chosen from the high block alone.

Apply Theorem 1 to these $Y$. For each letter the resulting pairs
$(D,D_i)$ vary in an analytic family of rank **ten**, with
$$
      \pi_{D_i}(\pi_D N)=\pi_{D D_i}N .                             \tag{1}
$$
The degree-24 products $D D_i$ also have image dimension ten. The
first equality uses $\deg(D\,\rho_{D_i}Y+\rho_D N)<24$ in the
identity obtained by substitution. The rank for the pair follows
from the two diagonal blocks. Multiplication of monic polynomials
has finite fibers by ordinary factorization, so dimension is
unchanged. One may shrink to a chart of rank ten also for the
product. All six-product quotients here use the **original** $N$.

Theorem 2 does not require that the seven-product program computing
$\pi_D N$ also compute the common completion $\widetilde Y$ of
Theorem 1. [The same seven-product space](JOINT-FIBERS.md) can be
retained in a different construction with an explicit change of readout.

## 2. Quotients and the dimensions of the remainder spaces

Use [the ordered charts](POLAR-LIFT.md#1-ordered-charts) with
$H,L,T=HL$ and $V=E+\langle H,T\rangle$. Each of the three fifth
products $P_i$ has degree 16, 20, 24 respectively. Write
$S_i=V+\langle P_i\rangle$. For each letter we take an ordinary
centered monic six-product output $Z_i^0$ and append
$$
 D_i=T+J_i,\quad J_i\in E+\langle H\rangle,\qquad
                 U_i=D_i Z_i^0+w_i,\quad
                 w_i\in E+\langle H,P_i\rangle.                    \tag{2}
$$
This parametrizes the required extensions with $31+5+6=42$
coordinates. A terminal $T$ readout may be absorbed using $D_i$
and the constant of $Z_i^0$.

For $D=T+J$ as in (2) one has $\pi_D(V^2)\subset V$, with $V^2$
the linear span of products. Indeed $T^2=(T-J)D+J^2$,
$T v=Dv-Jv$ for $v\in E+\langle H\rangle$. Products of two
elements in $E+\langle H\rangle$ have degree at most 16 with
no row 15. Their quotients by $D$ are in $E$ by centering.
In particular
$$
 \pi_{D_i}U_i=Z_i^0+\pi_{D_i}w_i,\qquad
          \rho_{D_i}U_i=w_i-D_i\,\pi_{D_i}w_i .                    \tag{3}
$$
The first correction is in $V$, so the first five products stay
unchanged. The remainder in (3) need **not** belong to $S_i$:
the product $D_i\pi_{D_i}w_i$ need not be old. What is available
is the residue class $\rho_{D_i}w_i\in\rho_{D_i}(S_i)$. To evaluate
the completion use $D_i(Z_i-\pi_{D_i}w_i)+w_i$, with the indicated
old correction, which costs one additional product. This is the
meaning of availability modulo the divisor throughout.

At eight products take $W=V+\langle A,B\rangle$, with the actual
polar pair of degrees 24 and 20 from [CUBIC-LINE](CUBIC-LINE.md).
Here $W\subset V^2$ as well. The eight-product output in row 39 has
the form $D Z^0+w$ with $w\in W$ and $Z^0$ a seven-product
readout. Thus $\pi_D(D Z^0+w)=Z^0+\pi_D w$ is another seven-product
readout in the same space. Its remainder is in $\rho_D(W)$.
Conversely any such remainder may be used, after subtracting the
old quotient of its chosen representative.

For general regular data used here,
$$
             \dim\rho_{D_i}(S_i)=6,\qquad \dim\rho_D(W)=7.           \tag{4}
$$
For the first assertion at the certificates, a kernel larger than
$\langle D_i\rangle$ would allow one to vary $w_i$ nontrivially
in its six-dimensional complement, keeping $U_i$ fixed by changing
the old readout of $Z_i^0$. This contradicts the injective
42-column differential checked below. For the second assertion
the same argument uses the seven-dimensional complement to $D$
inside $W$ and the invertible upper derivative. Specifically write
$U=(Z+P)(T+J_0)+cZ+W_0$ in the coordinates of CUBIC-LINE (4),
where $Z$ is the seventh product, $P$ uses all nonconstant basis
vectors of $W$, $J_0$ has constant zero, and $W_0\in W$. Write
$D=T+J_0+c$ to get $D(Z+P)+W_0-cP$. The constant in the inner
readout can be obtained by moving the $D$ coefficient of
$W_0-cP$ into that readout. The change to these coordinates is
invertible. Hence the indicated variations are legitimate.

## 3. A common transversal at 44

For a centered monic output take coefficients in increasing order
$0,\ldots,42$. First use the target
$$
 M=X^{44}+X^3+\sum_{r\in\{5,6,7,9,10,11\}} c_r X^r .
$$
Fix the three dyadic entries $c_6,c_{10},c_{11}$ in
[the data](common_fiber.json). Solve the three polynomial identities
$U_i=M$ simultaneously, using the three lists of 42 parameters in
(2) and the three coefficients $c_5,c_7,c_9$. This is a square
system of size 129. The interval check in §5 gives a real solution
with invertible derivative and three distinct $D_i$. At this solution
each quotient in (3), with the correction applied, has an invertible
31-column differential as a six-product output. A separate
43-dimensional solve gives a regular seven-product inverse of $M$,
with the required real sign.

Consequently the high block, the free entries on $E$, and the five
remaining rows at $3,6,8,10,11$ can be changed independently in a
neighborhood. The other three rows at $5,7,9$ are solved for. Each
42-column derivative is injective and the three normals restricted
to the three solved coordinates are independent, by the invertible
joint derivative. This proves transversality even at fixed high block.

To check the rank of the resulting divisor maps, fix the high block
and the four $E$ entries. Treat all eight low entries outside $E$
as unknowns, giving 134 variables including the 126 program
coordinates. Augment the 129 equalities by the following five
coefficients of one divisor at a time.

| Divisor | Coefficient indices |
|---|---|
| $D_A$ | $0,7,5,2,4$ |
| $D_B$ | $0,1,2,4,3$ |
| $D_C$ | $0,2,4,1,8$ |

All three square derivatives are invertible. Hence each divisor has
rank five on that same manifold.

For an arbitrary centered monic $Y$, the high block of
$s^{-44}Y(sX)$ tends to the high block of $M$ as $s\to+\infty$.
Apply the preceding construction and undo the dilation. This gives
all claims in Theorem 1. The size of a suitable $s$ may be chosen
locally uniformly in the given high block. No approximation of the
high entries is involved. The output entries below 12 are allowed
to change.

## 4. The first division at degree 56

Use the actual regular eight-product chart at $X^{56}+X^3$ in
[CUBIC-LINE](CUBIC-LINE.md). The degree-12 divisor $D$ is the
last operand including the readout on the seventh product. The
quotient $\pi_D(X^{56}+X^3)$ has a regular seven-product inverse
over the very same six-product space, after the correction in §2.
This last regularity is checked in [the joint calculation](JOINT-FIBERS.md).
It is important to divide the whole readout by $D$, including its
degree-24 and degree-20 parts.

In the 55-coordinate chart replace output rows $8,7,6,10,11$
respectively by divisor rows $0,2,1,4,5$. The resulting derivative
is invertible at the same point. Therefore at fixed high block
there is a five-dimensional family of divisors with those five
independent entries. The high block and the other low entries may
be held fixed in these local coordinates. In particular an arbitrary
nearby change to the high block is allowed. Scaling any fixed $N$
to have high block near that of $X^{56}$ and undoing the free
operations proves Theorem 2. The construction of Theorem 1 can be
made on a neighborhood of any one resulting quotient, as needed
for the rank-ten statement.

The rank five is sharp on a given regular branch at fixed high
block, both at 44 and at 56. In fact whenever a divisor $D=T+J$
is supplied by that regular lower inverse of $\pi_D U$, lift it
using the additional five entries in $J$. For a quick upper bound
in the certified neighborhoods use (4). The 44 extension has 42
parameters, with 31 independent high entries since the joint
derivative in §3 is invertible. Its fixed-high fiber has dimension
eleven. At fixed divisor at least six of these directions come
from the free terminal readout. Hence the divisor rank is at most
five. At 56 there are 55 parameters, 43 independent high entries,
and seven free remainder directions at fixed divisor. This gives
the same bound. There is also a direct lower rank argument at 56.
A variation fixing the high block and $D$ fixes the quotient.
Its regular seven-product inverse cannot change infinitesimally,
so the only variations left are the seven remainder coordinates.
This gives rank at least $12-7=5$, independently of the specific
minor used to select divisor coordinates. These statements use
the displayed programs in their regular neighborhoods. No claim on the dimension of a special
fiber elsewhere is needed.

**Local coordinates over each actual lower inverse.** Modulo the four
free $E$ entries, the common completion manifold has dimension 36.
Near the solution, at **any** of the three letters, prescribe the
31 parameters of its six-product inverse after quotient correction
and the five coordinates of $J_i$ in its old basis. These are
independent local coordinates on that manifold. Indeed fixed
infinitesimal data give zero variation of $D_i$, hence zero variation
of the high block since it is the high block of $D_i Z_i$.
The divisor rank in §3 forces zero variation of the remaining five
low coordinates. Thus the 36-by-36 differential is injective.
One may use $Z_i$ itself in place of its program parameters by
the certified lower rank. The four free $E$ entries alter only
the final readout of the extensions and leave the corrected
quotients and the divisors unchanged.

This has a consequence for typical costs. In any nonempty open set of
upper targets one may arrange that **all three** quotients avoid
any prescribed lower-dimensional semialgebraic exceptional sets.
Indeed take a local family over some high block of the set, with
the actual remainder of the input still free. Each projection to a
corrected quotient is a submersion by the local coordinates, so
the inverse images of the exceptional closures are nowhere dense.
This argument also works for a nested family over an open set at
56. The first quotient map is a submersion on that family. To see
this, fix the remaining seven entries of the low block at 56 in
the rank test of §4. Vary the high block and the five remaining
entries. The resulting 48-dimensional family projects with
invertible derivative to the 43 parameters of the corrected
seven-product inverse and the five coordinates of $D-T$. Indeed
these data determine the high block and $D$, whose five tested
entries complete a local coordinate system. This proves the
submersion and one can apply the previous argument again.
In particular if there is an open upper gap, it contains an open
patch admitting these choices with typical lower costs 6 at all
three letters, and also 7 at the intermediate step for degree 56.
This is about a patch inside every open region of a hypothetical
gap, without declaring any preassigned special target typical.

## 5. Verification

Run with assertions enabled, from this directory.

* [Integer verification](common_fiber.py) and
  [the joint program](joint_fibers.py) use the standard library.
  [Replay](joint-fibers-replay.txt). The proposals for the first
  center are scaled by $2^{-46}$ in the data file. Coordinates
  $5,7,9$ are refined, while $6,10,11$ are fixed exactly.
* [Independent verification](joint_qcheck.py) uses python-flint
  with real balls at 640 bits and differentiates the two genuine
  products at seven with their spacing $t=\sqrt\kappa$.
  [Replay](joint-qcheck-replay.txt). It verifies the rank-five
  assertion over the same three-branch system by implicit
  differentiation. For **each** of the three divisors its five
  coefficients at $0,1,2,3,4$ can in fact be used as local
  coordinates on this family, in the centered variable.
  Additionally it checks that the other two extension normals
  restrict independently to the two directions $H_i,\rho_{D_i}P_i$
  modulo $E$, by square matrices of size 86.
* [Reverse verification](joint_arb.py) and its
  [replay](joint-arb-replay.txt) independently cover the degree-56
  center and its corrected quotient using 800-bit real balls.

The integer tests use closed boxes in the coefficient maximum norm,
as in [the cubic-line certificates](CUBIC-LINE.md). For the 129
equations the radius is $2^{-115}$, the preconditioned center
displacement is below $2^{-127}$ and the derivative defect below
$1/16$. The dominant seven-product test treats the whole resulting
target box as data, with radius $2^{-73}$ in its own coordinates,
displacement below $2^{-80}$ and defect below $1/16$. In both
cases the displacement plus radius times defect is smaller than
the radius. This proves real zeros with invertible differentials.
The additional 31, 134 and 55 dimensional rank checks use a
preconditioner with row-sum defect below $2^{-24}$. The proof
uses the exact division identities to establish the old readouts.
Interval consistency with zero alone would not establish identities.

## 6. Why the three divisors cannot simply be identified

In centered coordinates use $y_i=Y_{44-i}$ and $d_i=D_{12-i}$.
Put $c=y_5-y_2 y_3$ and $e=d_5-d_2d_3$. Any divisor supplying
the high block by (2) must satisfy
$$
 \begin{array}{ll}
 A:& 3e=c+(y_2-3d_2)(y_3-3d_3)/2,\\
 B,C:& 4e=c-(4d_2-y_2)(4d_3-y_3).
 \end{array}                                                       \tag{5}
$$
Indeed the logarithmic drops of $D$ are those of $T$. The high
block of $Y$ has the three drops of $T^3\phi^2$ in A, where
$\phi$ is the second monic quartic, or of $T^3H$ in B and C.
The quartic $\phi$ or $L=T/H$ has fifth logarithmic drop equal
to minus the product of its second and third drops. This gives
(5), including for limiting finite divisors.

A divisor common to A and either B or C would therefore satisfy
$$
 y_5+4y_2y_3-18(y_2d_3+y_3d_2)+66d_2d_3=0 .
$$
For the high block of $X^{44}$ this forces $d_2d_3=0$. In B and
C at this block one has $H_6=-3d_2$, $H_5=-3d_3$,
$L_2=4d_2$, $L_1=4d_3$, $H_3=21d_2d_3$ by the same three
equations. Thus $\operatorname{res}(H/L)=77d_2d_3=0$, excluding
a common divisor on the regular branches constructed above.
This does not exclude a degenerate representation. The independent
divisors in Theorem 1 are mathematically relevant even at its
starting high block.

The rank loss at $h=0$ is intrinsic to the displayed ordered
coordinates. Put $q=X^4+(H_6-L_2)X^2+(H_5-L_1)X$. Then
$Lq-H\in E$ exactly when $h=0$. In that case varying $H$ by $s q$
keeps both $V_8$ and $V$ fixed. All later operands and readouts
may be kept fixed by triangular changes of coordinates. The
variation gives a nonzero kernel at the six-product map.

At any high block, a common divisor in B and C would force a
common space $V$ since $[H]=[Y]-3[D]$ determines $H$ modulo
$E$ and $V=E+\langle H,D\rangle$. If A and either B or C
use the same divisor **and** the same $V$, their octic classes
coincide and the two head equations give $[H]=2[\phi]$.
Thus $\phi^2\in E+\langle H\rangle$. In A, adding $s\phi$ to
the monic twelve at the fifth gate adds $s\phi^2$ to its product.
It can be subtracted in both last operands, giving a kernel in the
A chart. These arguments apply to the stated charts and allow
unrelated programs at the same target.

## 7. What this implies for real gaps

At fixed high entries the simultaneous completion at 44 retains
nine low degrees of freedom out of twelve. Near it the three
individual extension sheets are hypersurfaces. Their union by
itself has no interior there as a family of these local sheets,
whereas a neighborhood of the same point is covered by the
dominant seven-product map. This is an actual change of program.

In particular, suppose **any** complete degree-44 target belongs
to the true open gap at seven. There are still five-dimensional
families of usable real divisors in A, B and C, with regular
six-product quotients of that very target. The same assertion
holds for every point of its whole affine remainder fiber using
the same choices. At degree 56 the corresponding assertion holds
with regular seven-product quotients and with all three nested
quotients of (1). Even membership of the divisors in the actual
lower spaces does not allow one to infer failure of those
quotients from failure of the upper target.

What may differ is precisely the remainder. For example, on a
given lower inverse $Z=\pi_D U$ with old space $S$, the target
$U$ can be evaluated by the displayed last product and a readout
from $S$ exactly when $\rho_D U\in\rho_D(S)$, provided
$\pi_D S$ is old as in §2. At 44 even the union of the three
direct extensions is restricted to nondominant histories.
Failure there says nothing conclusive about the parallel
degree-24 pair or about any other upper program. None of these
observations decides the existence implications in
[the two local convexity tests](TYPICAL-COST.md).
