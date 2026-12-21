# Reflection at a monomial, free coordinate changes and odd local degree

Let a real smooth chart of circuits give a monic polynomial of degree r.
Use the r coefficients below the leading one as the target of a map f,
so the monomial corresponds to zero. Reflection on the target is
$Y(X)\mapsto(-1)^rY(-X)$. Write $Y_+,Y_-$ for the two eigenspaces
on the lower coefficients. For even r both have dimension $r/2$.
Suppose an affine involution of the source intertwines the map with
reflection. At a fixed source point p use p as local origin, writing
$E,O$ for its even and odd tangent spaces. In particular $f_-(e,0)=0$.
The statements below are local to a specified chart and symmetry.

## 1. Three tests

**Rank and the scaling direction.** The differential is block diagonal,
with blocks $J_+:E\to Y_+$ and $J_-:O\to Y_-$.
Call a gauge a smooth family of local source changes preserving the
entire output. Its tangent directions lie in the kernel. For a symmetry
preserving gauge slice one may do the counts after restricting to
the slice. A gauge defined just on the fixed locus can be used there
to bound the even rank.

Suppose in addition positive dilation acts on source coordinates by
$s^{w_j}$ with weights $w_j\ge0$, commutes with the involution,
and acts on coefficient i by $s^{r-i}$. At a monomial preimage the
Euler vector $(w_j p_j)_j$ in the original coordinates belongs to
the even kernel by differentiation. It is nonzero unless every
positive-weight coordinate vanishes. It contributes an extra loss
only if it is independent of the already counted kernel.
At a dilation-fixed point a derivative in output weight u is possible
only from source weight u, by differentiating the scaling identity.
In particular a missing weight there forces a rank defect.

**A local obstruction from a saturated odd kernel.** Suppose the full
odd kernel is tangent to genuine output-preserving local gauges in the
following sense. There is a complement $O'$ to $\ker J_-$ in O, and
the source points near p are the images of points on $E\oplus O'$
under these changes. It suffices to have smooth changes with parameters
whose tangent vectors project onto $\ker J_-$ along $E\oplus O'$,
by the inverse function theorem. On this slice take a projection
$P:Y_-\to\operatorname{im}J_-$. Then for **every** $\eta>0$ a
neighborhood of p has image satisfying
$$
                \|(1-P)f_-\|\le\eta\|P f_-\| .                      \tag{1}
$$
In fact $(e,o)\mapsto(e,P f_-(e,o))$ for $o\in O'$ is a local
diffeomorphism. In its coordinates $(e,w)$ the missing component
$g(e,w)$ vanishes when $w=0$ by reflection and uniqueness. Its
w-derivative vanishes at the base point. Integrating that derivative
gives (1), which also holds on a smaller full source neighborhood by
the gauge parametrization. When $\operatorname{im}J_-\ne Y_-$ this
excludes an open cone of odd outputs from that neighborhood. At a
monomial preimage a purely gauge kernel cannot give an odd leading
branch. This assertion does not exclude coverage from elsewhere.

**A sufficient odd-degree test.** Now suppose $J_+$ is onto and put
$c=\dim(Y_-/\operatorname{im}J_-)>0$. Choose $E'\subset E$ mapping
isomorphically onto $Y_+$ and $O'\subset O$ mapping isomorphically
onto $\operatorname{im}J_-$. Choose any c-dimensional subspace
$Z\subset\ker J_-$. Suppose $f(p)=0$. In the restricted chart
$E'\oplus O'\oplus Z$, solve
$$
                    f_+=0,\qquad P f_-=0
$$
for the first two variables by the implicit function theorem.
The solution $e(z),o(z)$ is even and odd in z respectively by
reflection and local uniqueness. The reduced map
$$
                 \psi(z)=(1-P)f_-(e(z),o(z),z)
$$
is odd. If zero is an isolated zero of $\psi$, the chart covers
a neighborhood of the monomial. Indeed on a small sphere the normalized
reduced map is an odd self-map of the sphere after a linear identification
of source and target. Its degree is odd by the odd mapping theorem
of [Borsuk](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/11/borsuk.pdf#page=1). In dimension one the two endpoint signs suffice.
For completeness, in positive sphere dimension the induced map on
real projective space preserves the degree-one class mod two, since a
path from a point to its antipode maps to such a path. Hence it preserves
the top power. The mod-two degree upstairs agrees with that downstairs
by counting a regular value: exactly one point in each inverse antipodal
pair maps to the specified lift. This argument works with smooth
approximation if needed. In coordinates $(f_+,P f_-,z)$ the full
restricted map has the form $(u,z)\mapsto(u,\Psi(u,z))$.
Deforming $\Psi(u,z)$ to $\Psi(0,z)$ on a small product neighborhood
does not introduce a boundary zero, since a zero requires $u=0$.
Thus the full degree is nonzero. For a monic target y,
$s^r y(X/s)\to X^r$ as $s\downarrow0$, so the same chart cost
evaluates every target of exact degree r by undoing the scaling and
restoring an arbitrary nonzero leading coefficient.

For $c=1$ and z denoting a nonzero kernel vector, the coefficient
of the cubic term along that line is
$$
 \frac16(1-P)\left(
 D^3f_-[z,z,z]-
 3D^2f_-\left[z,(J_+|_{E'})^{-1}D^2 f_+[z,z]\right]\right).         \tag{2}
$$
The first derivatives of the two solved variables vanish. Their
second derivatives are respectively
$-(J_+|_{E'})^{-1}D^2 f_+[z,z]$ and zero. Terms involving $J_-$
vanish under $1-P$, proving (2). Any nonzero leading odd coefficient
is sufficient, including one beyond the cubic. In higher dimensions
one may test that the leading odd homogeneous part never vanishes
on the unit sphere. The odd mapping argument requires an isolated zero,
not merely the formal count of kernel dimensions.

## 2. A singular but sufficient weighted test

Let $F:\mathbb R^r\to\mathbb R^r$ be the lower coefficient map of an
actual monic degree-r polynomial program, with $F(0)=0$. One can also
restrict a larger chart to r chosen coordinates. Suppose positive integer
input weights $a_i$ and target weights $b_j$ give a leading map
$$
 H_j(z)=\lim_{s\downarrow0} s^{-b_j} F_j(s^{a_1}z_1,\ldots,s^{a_r}z_r) .
$$
For a polynomial F, require each term in row j to have weight at least
$b_j$, so convergence is uniform on compact sets. For smooth F with
finite limits for all z, take the ordinary Taylor expansion through order
$\max b_j$. All lower weighted parts in each row must vanish identically,
since the first nonzero one of weight below $b_j$ would give a divergent
limit somewhere. The remainder after rescaling tends to zero uniformly
on compact sets since $a_i\ge1$. In either case H consists of the
weight-$b_j$ polynomial parts. Here the weights used
to take the local limit need not be the natural dilation weights.

Suppose

* the only real zero of H is zero,
* for every positive integer l, the number of $a_i$ divisible by $2^l$
  equals the number of $b_j$ divisible by $2^l$.

Then the program evaluates every real degree-r target exactly.
In particular the conclusion does not require a nonzero determinant at
the monomial or an isolated **complex** zero there.

To prove it, first consider a smooth map $h$ between real spaces of equal
dimension with isolated zero at the origin. Suppose it is equivariant for
two linear involutions with the same fixed-space dimension. The degree
modulo two at the origin equals that of the restriction between the fixed
spaces. Here is a local proof. Write the variables as $(e,o)$ as above.
Inside an invariant small ball, perturb the even target by an arbitrarily
small regular value for the fixed-space restriction. This gives finitely
many fixed zeros. Add an arbitrarily small linear term $Lo$ in the odd
component so each fixed zero becomes regular. This is possible by avoiding
finitely many determinant zero sets, since the odd dimensions agree.
One can make the perturbed map regular also away from the fixed space:
in the family with both the even translation and L as parameters the
evaluation differential in these parameters is onto at every $o\ne0$.
Sard's theorem applied to the projection of the resulting zero manifold
to parameter space shows regularity off the fixed space for almost every
choice. The property at the fixed zeros persists on a parameter
neighborhood by compactness and the inverse function theorem. All
perturbations can keep the boundary zero-free. Nonfixed zeros now occur
in pairs, proving the degree identity. For an even subspace of dimension
zero the restricted count is one.

Apply the identity to H, using sign $(-1)^{a_i}$ on inputs and
$(-1)^{b_j}$ on outputs. This is an equivariance by weighted homogeneity.
On the fixed spaces, halve all remaining weights and repeat. The
divisibility hypotheses give equal dimensions at every step. All
restrictions retain an isolated real zero, and eventually the spaces
are zero-dimensional. Thus the local degree of H is odd. Uniform
convergence on the unit sphere transfers the nonzero degree to the
rescaled F for each sufficiently small fixed positive s. Its image
therefore contains a neighborhood of zero, as does the unscaled F by
inverting the diagonal operations. Apply [the monomial test](WEIGHTED-LIFTS.md).

For example the final product of monic polynomials of degrees a and b
has target weights $1,\ldots,a+b$ and source weights $1,\ldots,a$
together with $1,\ldots,b$. Its monomial fiber consists of the two
monomials. If the binary expansions of a and b have no common nonzero
digit, the floor counts at all powers of two agree, so this argument
gives exact real coverage for independently available factors. The
differential at the monomial misses even the constant row when
$a,b>0$. The divisibility condition is sufficient, and is not necessary
for real coverage. For instance two real monic quadratics can produce
every monic quartic by grouping its complex roots into conjugation-stable
pairs, even though the count at divisor four fails. The advantage of
the test is that higher weighted terms may be added to the product
map without first solving the new factor equations, provided an actual
program with the indicated leading terms is available.

## 3. Two specific mirror charts

All inputs below use independent coefficients in the indicated spans.
Here $\rho$ denotes substitution $X\mapsto-X$.
Start with $X^2$, then $C=X^4+tX^3$ and one of
$$
 \begin{array}{c|c}
 r&Q\\\hline
 56 & X^6+aX^5+bX^3\\
 72 & X^8+2tX^7+aX^6+bX^5+cX^3 .
 \end{array}
$$
The first three products permit these readouts as in [the first-three-product classification](REAL-SIGN-TEST.md#6-reductions-that-can-be-made-before-this-test).
Write $W=\langle X,X^2,C,Q\rangle$ and use
$$
                 H=X(Q+\gamma X+uX^2+vC).
$$
The signs of the registers under reflection are determined by their
leading degrees. Thus at the fixed controls C and Q are even and H
is odd. In particular $\gamma=0$.

* For 56 compute $D=(H+F_1)(H+F_2)$ with $F_j\in W$.
  Then compute a pair of degree-28 products $P_+,P_-$, each of two
  factors in $D+W+\langle H\rangle$. The two final factors are
  independently in $P_++\langle P_--P_+\rangle+W+\langle H,D\rangle$.
  Their product has degree 56.
* For 72 compute a pair $P_+,P_-$, each a degree-18 product
  of two factors in $H+W$. Compute another pair $T_+,T_-$, each a
  degree-36 product of two factors in
  $P_++\langle P_--P_+\rangle+W+\langle H\rangle$.
  Each final factor is in
  $T_++\langle T_--T_+\rangle+W+\langle H,P_+,P_-\rangle$.

In each case add an arbitrary readout of the registers before the last
gate, including a constant. The leading coefficient stays one throughout.
These are specific degree patterns. They do not exhaust all charts
at their budgets.

Reflect the pairs with subscripts $+,-$ into each other, in corresponding
factor order. Swap the last two factors after reflection and in the
56 chart also swap the two factors of D. Each odd leading factor is
multiplied by $-1$ to preserve monicity. On a mixing coefficient of a
pair $P_++s(P_--P_+)$ the exchange sends $s$ to $1-s$.
This defines an affine involution on the raw coordinates even if the
two register values happen to be equal. With weights equal to the
difference between the input's leading degree and the degree of the
register being added, this involution commutes with positive dilation.
Mixing coefficients have weight zero. A readout on degree j has weight
$r-j$.

The source dimensions are as follows. The last column counts the
monic independent coefficients of the output.
$$
 \begin{array}{c|ccc|c}
 r&\dim E&\dim O&\dim E+\dim O&\dim Y_++\dim Y_-\\\hline
 56&29&28&57&56\\
 72&37&36&73&72
 \end{array}
$$
For 56 the fixed parameters consist of the two in H, four in the
first factor of D, ten in $P_+$, seven in the first final factor,
and six readout coordinates. For 72 the fixed counts are one in Q,
two in H, eight in $P_+$, twelve in $T_+$, eight in the first final
factor and six readout coordinates.

### The odd gauge

In either chart replacing $\gamma$ by $\gamma+\tau$ adds $\tau X^2$
to H. Every later factor and the readout can be kept **identically**
by substituting $H_{\rm old}=H_{\rm new}-\tau X^2$. In particular
every use with coefficient one at leading degree can be corrected by
a free coordinate at $X^2$. This triangular coordinate change is defined
without any nonzero minor. Its parameter is odd under the involution,
which negates $\gamma$. The slice $\gamma=0$ is invariant and removes
one odd dimension. Hence at all fixed points the odd rank is at most
27 and 35 respectively. At equality (1) applies, even if the even rank
has also dropped.

The script [mirror_ranks.py](mirror_ranks.py) verifies that the ranks
$(28,27)$ and $(36,35)$ of the even and odd outputs occur on the
respective fixed control spaces. The witness computation is over
$\mathbb F_{1009}$ using full coefficient lists and first variations
of the products with integer controls. Nonzero minors lift to
characteristic zero. For the odd and even blocks one may compute the
ranks on the full tangent domain since equivariance annihilates the
opposite eigenspace in each projection. The witnesses prove attainment
at fixed controls, with no assertion that their outputs are monomials. [Replay](mirror-replay.txt).

### An additional even gauge on the 56 fixed locus

At these controls $Q=X^6$, $C=X^4$, and
$$
    D=(H+a_0X)^2-(b_0X^2+c_0X^4+d_0X^6)^2.
$$
The changes $b_0\mapsto b_0+\tau$ and
$a_0\mapsto a_0+d_0\tau$ change D only in the old space.
Indeed the two degree-eight contributions cancel, since H is monic
of degree seven, and all the other changed terms are even powers of
degree at most six. Absorb the change in every factor of $P_\pm$,
every final factor and the readout. These substitutions stay on the
fixed locus. Thus we may calculate the fixed-locus rank in the
28-dimensional slice $b_0=0$, which is invariant under dilation.

At a monomial preimage in this slice any nonzero positive-weight
coordinate gives an Euler kernel, so the even rank is at most 27.
If every positive-weight coordinate vanishes, there is no input
coordinate of weight 48, including among the readouts. Hence the
coefficient of degree eight has zero differential by homogeneity.
The even rank is again at most 27. This proves a total rank bound of
54 at every mirror-fixed monomial preimage of this 56 chart.

The odd-degree test of §1 cannot succeed at any fixed point of these
two charts with this symmetry, even if the odd rank drops further.
Indeed the map sending a point to its gauge representative with
$\gamma=0$ is equivariant. After the gauge the odd dimension is one
less than the odd target dimension. If the odd cokernel has dimension
c and the even block is onto, project the gauge representatives of the
implicit solutions in §1 onto their remaining odd kernel coordinates,
of dimension $c-1$. This projection is odd. On every sufficiently
small sphere in Z it has a zero by Borsuk–Ulam (immediate when $c=1$).
At that point all the odd coordinates of the gauge representative
vanish, since the projected odd equations have a unique solution in
the complementary coordinates with the even ones held fixed. Hence
the reduced map itself has a nontrivial zero on every such sphere.
This obstruction to a particular local test does not exclude
global coverage or other local mechanisms.
