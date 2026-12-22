# An unavoidable choice of inverse for a matrix polynomial

Consider the polynomial map $f(A)=p(A)$ on real symmetric or complex
Hermitian matrices of order $n\ge1$, regarded as a real space.
The scalar polynomial $p$ is real of positive **odd** degree $D$.
The data are the matrix $A$ itself. There are no input sign labels,
artificial sectors or disconnected source pieces. The map is proper
and onto by spectral calculus. The source is a single smooth affine
space. Changing the sign of $p$ if needed, suppose its leading
coefficient is positive.

Let $I_1,\ldots,I_s$ be the open intervals separated by the strict
local extrema of $p$. Do **not** cut at stationary points of inflection.
Write $J_i=p(I_i)$ and use $\overline J_i$ for the closed ranges,
allowing unbounded intervals. Let $\tau$ be the minimum number of
these closed ranges covering the real line.

**Main result.** In the original matrix representation the smallest
number of continuously adjustable strategies covering all outputs
in Euclidean closure is
$$
                         {n+\tau-1\choose n}.                     \tag{1}
$$
This is also the least possible number across **all** continuous
semialgebraic presentations retaining the computation $A$ in the sense
of [STABLE-CORE](STABLE-CORE.md). It already holds on a sufficiently
large compact ball. If $\tau>1$, choosing the strategy after seeing the
target has zero worst error there and choosing any smaller menu has
strictly positive worst error, for any norm. Among degree-$D$ maps
this count is at most $\binom{n+(D-1)/2}{n}$ and the bound is sharp.

## 1. Topology of the inverse without a prescribed decomposition

**Lemma.** The three loci $R_f,M,O_f$ coincide. A matrix belongs
to them iff

* none of its eigenvalues is a strict local extremum of $p$, and
* distinct eigenvalues of the matrix have distinct images under $p$.

In particular this is a topological test and includes some points
where the ordinary derivative is singular.

**Proof.** If a spectral value $u$ is a local extremum, perturb
$p(A)$ by a small scalar multiple of the identity toward the locally
excluded side at $p(u)$. A nearby preimage must have an eigenvalue
near $u$ and its image must be near $p(u)$. The only possible output
eigenvalue there is the perturbed value, a contradiction.
If distinct eigenvalues collide, $A$ is nonscalar on an eigenspace
of $Y=p(A)$. Choose a Hermitian perturbation $B$ supported on that
space and not commuting with this block of $A$. Every preimage of
$Y+tB$ commutes with $Y+tB$. Its compression to that block commutes
with $B$ when $t\ne0$, ruling out convergence to $A$. In either case
openness fails.

Conversely the finitely many different eigenvalues of $Y$ have
disjoint small neighborhoods and each has a continuous scalar inverse
taking the prescribed value at the center. Use these inverses on the
corresponding spectral clusters of a nearby output. The resulting
Hermitian matrix converges to $A$ as the output tends to $Y$.
For instance on any sequence take a subsequence of diagonalizing
orthogonal or unitary matrices converging in the compact group.
The inverse is scalar on each limiting repeated block, giving the
same limit on every such subsequence. The two conditions persist on
an open neighborhood of $A$, since within each single input interval
the scalar function is injective and distinct clusters have separated
images. This proves the lemma. $\square$

**Lemma (components).** Sort output eigenvalues increasingly,
$\lambda_1\le\cdots\le\lambda_n$. For each position record the
interval of the corresponding input eigenvalue. Components are
precisely the feasible words $w=(w_1,\ldots,w_n)$ under this rule.
Their closed outputs are exactly
$$
         B_w=\{Y:\lambda_i(Y)\in\overline J_{w_i}\ \forall i\}.
                                                                    \tag{2}
$$
A word is feasible iff the open intervals admit a strictly increasing
list of values in that order.

**Proof.** Distinct letters cannot exchange order along a path in
the open locus. A collision would violate the first lemma, and a
letter can change only by passing a scalar extremum. At a repeated
output value all corresponding letters agree. The word is locally
constant, since nearby separated clusters stay separated. For a fixed
word, the vector of sorted output eigenvalues lies in a convex set,
with the interval conditions and strict inequality for consecutive
different letters. One can perturb any such vector to strict order.
Apply the scalar inverses to an interpolated vector and conjugate by
orthogonal or unitary matrices. In the real case special orthogonal
matrices suffice, since a sign change in one basis vector adjusts
the determinant. The resulting parameter set is connected. Finally
any weakly ordered list in the claimed closed intervals is a limit by
interpolating with one strictly feasible list. This proves (2). $\square$

## 2. The exact count

Discard repeated or contained closed ranges. The remaining ones can
be sorted by strictly increasing left endpoints and also have strictly
increasing right endpoints. Replacing a contained range by a larger
one and sorting the letters in this order can only enlarge (2).
For adjacent letters in reverse order, a pair of increasing values
belonging to the reversed intervals lies in their intersection,
so the ordered assignment works as well. All sorted words on
the remaining alphabet are feasible, by selecting ordered interior
values, with small separations for repetitions.

The inclusion-maximal distinct closed outputs are exactly these
sorted words. Indeed each coordinate of a sorted word can range
over its entire closed interval in (2), by extending to the left
with admissible smaller or equal entries and to the right with
larger or equal entries. Thus containment between two sorted
maximal-range words forces equality coordinate by coordinate.
A smallest covering family may be much smaller than this antichain.

Choose a minimum scalar cover. Assign sorted values to intervals
of the cover and sort the resulting letters as above. All multisets
of $n$ letters from these $\tau$ intervals give a covering family
of size (1).

For the lower bound use the following interval argument. There
exist $\tau$ increasing real witnesses $z_1<\cdots<z_\tau$ such
that **no single closed range contains two**. Start far to the
left of all finite endpoints, and among intervals containing the
first witness take one reaching farthest right. If its right end
is finite take the next witness just beyond it, before any strictly
larger finite endpoint, and repeat. The selected intervals cover
without leaving gaps, since an interval reaching the next witness
has left end at or before the preceding right end. The successive
right ends strictly increase. No interval reaching a witness can
reach the next by maximality. The construction gives a cover and
an equally large set of witnesses, so its length is $\tau$.
With one interval equal to the real line a single arbitrary witness
suffices.

Now take a diagonal matrix for each multiset of $n$ witnesses.
Each component closure can contain at most one such sorted spectrum.
These are finitely many matrices, so a large compact ball already
tests the full count. The finite family of component closures gives
a positive lower bound on the worst error of a smaller menu. The
first lemma and [the simultaneous minimum theorem](STABLE-CORE.md)
transfer this obstruction to every continuous presentation. Choosing
a different solution for each target is allowed throughout. $\square$

## 3. Sharp degree bound and stability

The number of strict extrema is an even number $2a\le D-1$.
The $a+1$ increasing branches cover the line with their closed
ranges. Indeed each decreasing branch goes from the upper end of
one increasing range to the lower end of the next, so consecutive
ranges overlap or the previous union already reaches farther right.
More explicitly, starting with the leftmost half-line, each next
increasing range starts below the previous one's right endpoint.
Thus $\tau\le a+1$.

For $D=2r-1$ take
$$
        p_\epsilon(x)=\int_0^x
              \prod_{i=1}^{r-1}((t-i)^2-\epsilon^2)\,dt
$$
with $\epsilon>0$ sufficiently small. At zero parameter the primitive
is strictly increasing, with strictly separated values at the integers.
For small positive parameter each pair $i-\epsilon,i+\epsilon$ gives
a local maximum and minimum. The small descending ranges are disjoint
and ordered, and each lies in both neighboring increasing ranges.
There are $r$ scalar witnesses, one in each part covered by only one
increasing range, and hence $\tau=r$. The construction includes $r=1$
with empty product. The degree bound is attained.

For fixed degree the example persists on a Euclidean open set of
polynomial coefficients. The simple real zeros of the derivative
remain simple and ordered, with the strict separations of critical
values preserved. Choose witnesses with strict room in their ranges,
then a common sufficiently large test ball. The same witnesses give
a uniform positive error bound for menus below (1) after shrinking
the coefficient neighborhood, by the positive distance of each
excluded witness from the other closed scalar ranges and continuity
of ordered eigenvalues. This is stability for a specified family
of perturbations. Arbitrary perturbations of a presentation need
not preserve its open components.

## 4. From the scalar folds to a normalized test

For a scalar cubic $p(u)=u^3-3a^2u$ with $a>0$ put $b=2a^3$.
The left, middle and right closed ranges are $(-\infty,b]$,
$[-b,b]$ and $[-b,\infty)$ respectively. All $3^n$ words are feasible.
The maximal ones are the $n+1$ choices of a cut between left and
right. With $p_+$ copies of the right letter the output condition is
$$
      \#\{\lambda>b\}\le p_+,\qquad
      \#\{\lambda<-b\}\le n-p_+ .                                \tag{3}
$$
For $0<b<n^{-1/t}$ every cut has a private unit Schatten $t$-norm
matrix, with all eigenvalues $\pm n^{-1/t}$ and that sign count.
Thus **on the unit sphere itself**, precisely $n+1$ strategies
are necessary. This is an intrinsic covering advantage of a single
irreducible polynomial source. No classification by signs of
summands was supplied to the model.

At $a=0$ the map is the matrix cube and has a continuous inverse
on the entire space. One member then suffices. Consequently the
jump in the stable count can occur along a family of proper maps
with fixed total output and no loss of compactness at finite
targets.

## 5. Entire error curve in the operator norm

Take the operator norm both for error and for the ball of radius
$R>0$. Enlarge each closed scalar range by $\delta\ge0$ on either
side, and let $\tau_\delta(R)$ be the minimum number of enlarged
ranges covering $[-R,R]$. Then
$$
 W_j\le\delta\quad\Longleftrightarrow\quad
                  j\ge\binom{n+\tau_\delta(R)-1}{n}.               \tag{4}
$$
The original and the presentation-minimal errors coincide.
The same holds on the full space with suprema and possibly infinite
errors by taking the scalar cover on the full line.

For necessity apply the witness argument in §2 to the enlarged
intervals, starting at $-R$ and stopping upon reaching $R$ on the
bounded test. Sorted eigenvalues change by at most the operator
norm perturbation by the min-max principle. Hence a single
component can approximate at tolerance $\delta$ at most one
witness multiset. Distances to these closed sets are achieved.

For sufficiency choose a minimum cover by enlarged intervals. One
may start with the original maximal ranges, since enlarging them
preserves each containment. Order the chosen letters by their
original endpoints, discard any redundant members, and assign
the target eigenvalues in sorted order as before. Clip each
eigenvalue to the corresponding **original** interval. The
clipped list stays sorted, since clipping is increasing in the
value and in each endpoint. It is therefore in an actual component
closure (2). The individual errors are at most $\delta$. Use the
target eigenvectors to obtain the matrix bound. This proves (4).
For the cubic the only finite transition for positive $R$ is at
$\delta=\max(0,R-b)$. Below it all $n+1$ members are needed.
At and above it one suffices.

This gives a calculation by sorting scalar endpoints, checking
gaps and counting multisets. The critical tolerances are among
zero, distances of the endpoints of the test interval to scalar
range endpoints, and half the positive separations between scalar
range endpoints. No enumeration of matrix inverse words is needed.

### Ball, sphere and block composition

On the **operator norm sphere** of radius $R$ the minimum count at
tolerance $\delta$ for $\tau=\tau_\delta(R)\ge2$ becomes
$$
                  \binom{n+\tau-1}{n}-\binom{n+\tau-3}{n}.          \tag{5}
$$
For $\tau=1$ one member suffices. Use the convention that a binomial
coefficient with smaller nonnegative upper index is zero. In the
witness construction use $-R$ first and move the last witness to $R$.
No enlarged interval can then contain two witnesses, since reaching
both an earlier witness and $R$ would include the old last witness.
Every multiset containing at least one of these two endpoints gives a
sphere target. Conversely every sphere target has an endpoint in
its spectrum. In a minimal sorted cover assign $-R$ to the first
letter whenever present and $R$ to the last whenever present. Sorting
retains them. Counting these words gives (5).

For independent ordered matrix blocks of sizes $n_i$ with their own
polynomials and the maximum of their operator norms, the ball count
is the product of the counts in (4). Indeed pointwise openness for
a product map holds exactly when it holds in each factor, by testing
product neighborhoods. Thus the stable and robust components are
products, and the Cartesian product of the scalar witness multisets
gives a matching lower bound. On the sphere subtract the product of
the counts of the interior-letter multisets, taking that count as
zero whenever a block has only one or two letters. Use endpoints
in a block with one letter for its single witness and regard that
letter as an endpoint letter. The preceding assignment works
blockwise. In particular $n$ independently labelled scalar channels
require $\tau^n$ strategies on the ball for one common polynomial,
whereas one Hermitian block of order $n$ requires
$\binom{n+\tau-1}{n}$. The continuous rotations of eigenspaces are
essential to the reduction to multisets.

## 6. Precedents and scope

The distinction between primary and nonprimary matrix functions is
classical. See [Higham and Lin, *Matrix Functions. A Short Course*,
MIMS 2013.73, §3.1.5](https://eprints.maths.manchester.ac.uk/2067/1/paper.pdf#page=7).
The collision condition is already part of the nonsingular differential
criterion in [Fasi and Iannazzo, MIMS 2018.35, Propositions 7–8](https://eprints.maths.manchester.ac.uk/2646/3/faia19.pdf#page=10).
At simple real folds our open-locus test agrees with it. For stationary
inflections the topological condition permits an inverse even when the
derivative is singular. Spectral calculus, eigenvalue perturbation,
greedy interval covering and the counting of multisets are background.
The results being tested here combine the component rule, resistance
to arbitrary continuous refinements, and exact simultaneous covering
and error counts. No claim of first discovery follows from the cited
comparisons.
