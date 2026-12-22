# A quadratic bound for the joint coverage test at 56

Consider the 11 tilted and 21 horizontal families of
[QUARTIC-COMPETITION](QUARTIC-COMPETITION.md). Write $h=N_{5,\ldots,54}$,
$A=N_4$, $B=N_3$, $x=(A,B,1)$, $e=(0,0,1)$. All data are real,
monic and centered. Closures include moving high blocks. We
will test, for fixed $h$ and $\eta\ge0$, whether
$$
        \text{every } (h,A,B) \text{ lies within } \eta
          \text{ of the joint dominant closure}.                    \tag{1}
$$
Distances in (1) allow all reduced coordinates to move, including
entries of $h$. At $\eta=0$ this is exactly the nonoverlap test
of QUARTIC-COMPETITION §2. There is no general-position assumption
on the fixed block or on how endpoints meet.

**Theorem.** Count the antipodal pairs of connected components
of the lifted tilted data in §1, excluding the pair containing
the poles. Write their number as $n$. An invariant component
already suffices for (1). Otherwise it suffices to check at most
$$
                         1+n(n+1)/2                                \tag{2}
$$
possibilities. For each, one of the following witnesses is
necessary and sufficient for that possibility to give no miss.

* At most four tilted data give a nonnegative balance, independent
  of the horizontal histories.
* At most two tilted data give a lower cubic bound and at most two
  give an upper cubic bound. A single connected part of the
  horizontal coverage at tolerance $\eta$ joins the two bounds.

Use the orientations prescribed in §2. In the second test the
bounds can be taken exact. Thus one can certify (1) with at most
$n+4(1+n(n+1)/2)$ tilted data besides the pole, plus connections
to the representatives and at most $1+n(n+1)/2$ horizontal
connections. The size counts points and paths, **not** algebraic
degrees, the cost of finding paths, or the cost of proving that
a proposed path consists of legitimate data. In particular $n$
counts geometric components. It need not be 11.

The test allows switches along any path of actual or limiting line
data, and along any horizontal interval of attainable or limiting
heights. No continuous program selection is required. For a
sufficient test one can certify just the paths used in the
witnesses, with no proof that all components were found. Section 4
gives a version permitting small jumps and approximate balances.

## 1. The compact line data at positive tolerance

Use both unit representatives $l=(p,q,r)$ of the projective line
$pA+qB+r=0$. Take the closure of the tilted program data
$(h',l)$ together, adjoining both poles $(h',\pm e)$ at every
$h'$. Now restrict to $\|h'-h\|\le\eta$. This gives a compact
semialgebraic set. With
$$
       \rho=\sqrt{p^2+q^2}\sqrt{\eta^2-\|h'-h\|^2}
$$
take its continuous image $T$ in $(l,\rho)$. Thus the same line
with the same allowance can be used for switching even when the
two underlying programs have different high blocks. The involution
is $(l,\rho)\mapsto(-l,\rho)$.

The tilted part passes at $(A,B)$ precisely if
$|l\cdot x|\le\rho$ somewhere on $T$. Indeed for nonpoles this is
orthogonal projection with the unused distance budget. Every point
of a finite limiting line is approached by genuine programs by
changing their final readouts. Conversely, extract a unit line
subsequence at any finite nearest output as in
[PLANE-GAPS §1](PLANE-GAPS.md). The poles themselves never pass.
The horizontal part passes precisely on the closed set
$$
                H_\eta=\{B:\operatorname{dist}((h,B),H)\le\eta\}
$$
of QUARTIC-COMPETITION. This includes the two tails at zero
tolerance. Components of $H_\eta$ are intervals, possibly points
or unbounded, and there are only finitely many. All component
counts used here admit uniform finite bounds by semialgebraic
triviality. We will only need the counts at the block in question.

If a connected component of $T$ is invariant, a continuous
evaluation cannot be strictly nonzero on it. Otherwise choose
one component $T_i$ from each pair, with $T_0$ containing
$(e,0)$. Every component is path connected. A tilted miss
requires $l\cdot x$ to have constant strict sign on each $T_i$,
with positive sign on $T_0$.

## 2. Which signs can matter?

Choose one representative $(l_i,\rho_i)\in T_i$, taking
$(e,0)$ in $T_0$. Use the line arrangement $l_i\cdot x=0$
for $1\le i\le n$. A point on any of these lines already passes.
All remaining sign words $s_i=\operatorname{sgn}(l_i\cdot x)$,
with $s_0=1$, occur on open cells. Each cell is convex.
Adding the $i$-th line cuts at most $i$ cells because its
intersections with the earlier lines split it into at most $i$
intervals. Repetition and parallelism do not increase the bound.
This proves (2).

For such a word put
$$
  Z_s=\bigcup_i\{s_i l-\rho e:(l,\rho)\in T_i\},\qquad
  O_s=\{(A,B):z\cdot x>0\text{ for every }z\in Z_s\}.
$$
Here $Z_s$ is compact and contains $e$. The nonempty $O_s$ are
exactly the components of the part missing the tilted test, by
the constant signs above and convexity. They are open by compactness
and bounded by the zero-tolerance exterior in
[LOW-PLANE-56](LOW-PLANE-56.md). The number bound is for this
tilted test, before slicing by horizontal gaps.

For an empty $O_s$, $0\in\operatorname{conv}Z_s$. Otherwise the
point of the compact hull nearest zero gives a linear functional
strictly positive on $Z_s$. Its third coordinate is positive by
the pole, so it rescales to an element of $O_s$. Conversely
a convex combination equal to zero precludes strict feasibility.
Affine dependence reduces the combination to at most four terms.

For a nonempty $O_s$ let its open cubic projection be $(b_-,b_+)$.
There exist nonnegative sums of at most two members of $Z_s$ each
giving exactly
$$
              (0,1,-b_-),\qquad (0,-1,b_+).                         \tag{3}
$$
Here and below the heights are finite. To see this, fix an
interior point with lift $y$. Then $z\cdot y$ is uniformly
positive on $Z_s$, so its positive hull is a closed convex cone
(use the compact convex hull and scalar multiplication).
The dual cone is given by the weak inequalities $z\cdot x\ge0$.
Any nonzero member of the dual cone has positive third coordinate.
Indeed it is nonnegative by the pole. If zero, adding positive
multiples to $y$ gives an unbounded ray in $O_s$. Consequently
its slice at third coordinate one is exactly the closure of
$O_s$, by taking mixtures with $y$. Both vectors in (3)
are nonnegative on the dual cone, hence belong to the original
cone by separation. Each vanishes at a point in the slice
attaining the indicated minimum or maximum. Only vectors $z$
orthogonal to that point can enter a positive representation.
They lie in a two-dimensional linear subspace. Eliminating
linear dependences with nonnegative coefficients gives (3).

A point of $O_s$ misses the joint test if its cubic value is
outside $H_\eta$. It follows that no miss occurs here exactly
when $[b_-,b_+]$ is contained in one connected component of
$H_\eta$. Indeed the open interval is the projection of $O_s$
and $H_\eta$ is closed. In particular **coinciding endpoints
cause no problem**. This proves necessity of the stated small
witnesses. Conversely (3) with any two finite proposed bounds
forces every point of $O_s$ strictly between them. Connecting
these bounds in $H_\eta$ suffices even without proving sharpness.

## 3. Verifying a certificate without decomposing the real inverse

For sufficiency, take **any** representatives in $T$, including the
positive pole. Enumerate their open sign cells. For every line datum
in a balance or bound exhibit a path in $T$ from its representative
with continuous lift ending at the specified unit vector. Equivalently
one may use a path ending at its negative and reverse its sign in
the sum. At a missed point the signs are transported along those
paths. Strict positivity of every adjusted vector on $x$ is now
forced. A balance is impossible. Two bounds put the cubic height
strictly between them and the horizontal interval covers it.
There is no need to enumerate additional data or restrict how
their branches can change the signs elsewhere. A path joining
antipodes also suffices by itself. The argument uses at most
one path per endpoint in the sums, with trivial paths allowed.

The following reduction can decrease the number of representatives.
Take zero tolerance. Replace each spherical component by the unit
normalizations of all its nonzero nonnegative sums, with both
orientations treated as a pair. Stop with full coverage if zero
is a convex combination within one component. Otherwise each
replacement is compact by strong separation of zero from its
convex hull. It is connected, and at any missing point its
evaluations keep the same strict sign. Therefore **every line
added this way is covered pointwise**. No assertion about one
program generating that whole line is used. Merge intersecting
replacements and repeat, checking for antipodal connections.
Every nonterminal round requiring a further convexification
strictly decreases the component count. At termination the
uncovered set is unchanged. In particular even components
without a common true generating line may become a single
sign choice. Each step can be justified using at most three
original directions per individual normalized conic sum in
$\mathbb R^3$, eliminating dependences as above.

For degree 56 the component of the pole has a useful additional
property at **every** fixed high block. Its positive combinations
contain a neighborhood of the pole on the sphere. In fact use
the two centers of [TILT-WINDING-56 §3](TILT-WINDING-56.md)
and both signed large dilations $r=\pm R$ at fixed $D=N_5$.
The resulting lines are $B=t A+uD+c$ with
$t=r(t_*+O(r^{-2}))$, $u=O(r^2)$ and $c=r^{53}$.
In the chart with third coordinate one, the four normals have
first two coordinates $(t,-1)/(uD+c)$. Multiplying these
coordinates by $R^{52},R^{53}$ respectively gives four points
tending to $(t_*,\pm1)$, with two strictly opposite choices
of $t_*$. Their convex hull contains zero in its interior,
also at all sufficiently large finite $R$. The paths extend
to the same positive pole in this chart. Thus this
convexification always starts with a two-dimensional piece.
The argument at positive tolerance may simply retain the
unmodified components of §1.

## 4. A quantitative test with no continuous inverse or exact joins

Here is one way to use approximate tilted and horizontal data
in a proposed budget transfer. Assume $|h_j|\le1$. By
LOW-PLANE-56 we need only handle a fixed box
$|A|,|B|\le M$, say $M=2^{2968}$. Indeed if one of these
coordinates exceeds $M$ in magnitude then the corresponding
weighted radius is greater than $2^{56}$, so
$2^{-100}(R/64)^{56-j}>1$ for $6\le j\le54$.
Put $L=(1+2M^2)^{1/2}$. Use unit normals as in §1,
now with no $\rho$ adjustment. Fix $0<\delta<1/(2L)$.

* Use genuine or limiting tilted lines over arbitrary
  $h'$ with $\|h'-h\|\le\delta$, and allow the two poles.
  A connection can be **any finite chain** of their oriented
  unit vectors with consecutive Euclidean distances at most
  $\delta$. The lift is part of the chain data.
* Apply the sign-cell test to the representatives. In the
  balance case allow a convex combination of signed normals
  of norm at most $\delta$. In the two-bound case allow
  nonnegative sums within $\delta$ of each vector in (3),
  with no bound on the coefficient sums.
* In the two-bound case require the entire interval between the
  two proposed bounds to lie in $H_{2\delta}$. This can be
  checked by a finite list of cubic heights spaced by at most
  $2\delta$ from one to the next, spanning the bounds and
  each in $H_\delta$. Alternatively one connected set
  of adequate heights suffices.

Then every reduced target lies within $4L^2\delta$ of the
joint dominant closure. Indeed if at some datum
$|l\cdot x|\le L\delta$, then its planar normal has length
at least $1/(2L)$. The triangle
inequality gives
$$
  1\le |l\cdot x|+\|(p,q,-pA-qB)\|
           \le L\delta+L\sqrt{p^2+q^2}.
$$
Orthogonal projection now costs at most $2L^2\delta$ in the
plane in addition to the high discrepancy. Otherwise all
chain vertices have $|l\cdot x|>L\delta$. A single step
changes evaluation by at most $L\delta$, so transported
signs are forced and a convex combination cannot have such
a small norm. The two approximate sums imply
$b_--L\delta<B<b_++L\delta$ when the bounds are in increasing
order. Thus the horizontal distance is at most $(L+2)\delta$.
Reversed bounds can be handled by requiring the closed interval
between them in either order. A chain to an antipode already
gives the estimate without the sign-cell test.

For an approximate reconstruction it is the
error of the **combined vector** that matters. In particular
endpoint errors in normals must be multiplied by their respective
weights before summation.

This gives a sufficient transfer test. If such data can be made
on a dense set of normalized $h$ with
$\delta\le K\epsilon^\alpha$ whenever
$\mathcal E_7<\epsilon\le1$, for fixed independent $K,\alpha>0$,
then
$$
                      \mathcal E_8\le C\mathcal E_7^{2\alpha/53}.
$$
Use (2) of QUARTIC-COMPETITION, continuity of distance and
$\epsilon\downarrow\mathcal E_7$. For $K\epsilon^\alpha$
outside the small range enlarge $C$ using the trivial unit
upper bound. No such construction from the seven-product
error is assumed.

## 5. Scope and size

The cell count (2) cannot be improved from semialgebraicity
and a two-dimensional pole component alone. Take all real
lines missing the open unit disk, both orientations and the
poles. They cover exactly the closed exterior, since a point
on or outside the circle has a line perpendicular to its
radius there. Add $n$ isolated projective lines in general
position with all pair intersections in the open disk, each
line meeting the disk. Start with distinct slopes and choose
sufficiently small generic intercepts. Line $i$ divides $i$
cells there, so the number of open holes is exactly (2).
This example counts possible tilted cells, with no claim about
realizability by the MF-25 histories or about the minimum
certificate size.

The [dual graph count](VERTICAL-CUT-56.md) also accounts for
multiplicities and branch intersections. The present bound uses
only the sign selections needed for coverage. It does not
estimate the component count of the actual inverse problem
or decide (1) for arbitrary $h$. In particular it leaves open
whether a joint gap exists.
