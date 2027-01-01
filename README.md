# The extension complexity of polygons is of square-root order in the worst case

For each $n\ge 3$, **every** convex planar $n$-gon has a bounded linear extension
with at most $168\sqrt n+6$ inequalities. For the same $n$, **some** convex
$n$-gon requires at least $\sqrt{8n}-3$ inequalities. These two statements
determine the order of the worst case. The argument concerns the plane and leaves
the optimal constants undetermined.

The links below point to the 43 proofs in [the comparator list](comparator.polygonxc.json).
The [independent Challenge](statement/PolygonXCPalomarChallenge.lean) gives
their precise statements and definitions.

## Which polygons satisfy the bounds?

Write $P$ for the convex hull of a list of $n$ points in the Euclidean plane.
An extension is a nonempty, bounded real polyhedron given by $Az\le b$ and
$Ez=c$ in any finite dimension, together with a **linear** map whose image
of the polyhedron is exactly $P$. Its size counts only the rows of $A$.
For a nonempty hull, $\mathrm{xc}(P)$ is the least such size.

* **Upper bound for each input.** Every list with $n>0$ admits an extension of
  size at most $168\sqrt n+6$, even with repeated points or interior points.
  For the polygon conjecture, $n\ge3$ and one of the two cyclic orders
  (the given order or its reversal) must give oriented-angle sign $+1$
  for **all** increasing triples of indices. The same constant $C=174$ works for all such lists
  in $\mathrm{xc}(P)\le C\sqrt n$. See [`planar_hull_formulation`](proof/PolygonXC/Solution.lean#L52 "PolygonExtensionComplexity.planar_hull_formulation") and [`polygon_extension_complexity_sqrt`](proof/PolygonXC/Solution.lean#L62 "PolygonExtensionComplexity.polygon_extension_complexity_sqrt").
* **Lower bound under additional hypotheses.** Suppose every listed point is
  extreme in $P$ and all $2n$ coordinates are algebraically independent over
  $\mathbb Q$. Every extension of size $m$ then satisfies $8n\le(m+3)^2$.
  For each $n$ there exists a list satisfying the polygon predicate and both
  hypotheses. In particular, there is a witness with
  $8n\le(\mathrm{xc}(P)+3)^2$. See [`generic_ef_lower`](proof/PolygonXC/LowerGeneric.lean#L26 "PolygonXC.generic_ef_lower"), [`generic_polygon_ef_lower_exists`](proof/PolygonXC/LowerPolygonGeneric.lean#L23 "PolygonXC.generic_polygon_ef_lower_exists") and [`generic_polygon_xc_lower_exists`](proof/PolygonXC/LowerPolygonGeneric.lean#L33 "PolygonXC.generic_polygon_xc_lower_exists").
* **Worst case.** Let $\mathrm{worst}(n)$ be the supremum of $\mathrm{xc}(P)$
  over the polygon lists of size $n$. For $n\ge3$, [`worst_bounds`](proof/PolygonXC/Worst.lean#L22 "PolygonExtensionComplexity.worst_bounds") gives
  $\sqrt{8n}-3\le\mathrm{worst}(n)\le168\sqrt n+6$, and [`square_root_order`](proof/PolygonXC/Worst.lean#L35 "PolygonExtensionComplexity.square_root_order") gives
  $\sqrt n\le\mathrm{worst}(n)\le174\sqrt n$.

The existence statements use the Lean predicate even for $n<3$, where the
triple condition is vacuous. The formulation construction requires $n>0$.

## From chains to bounded extensions

A family of columns has **width** $r$ if there is a single nonnegative matrix
$U$ with $r$ columns such that each target column is $Uc$ for some nonnegative
vector $c$. The coefficients may depend on the target. The family may be
infinite, and no upper bound on entries is imposed here.

A chain has strictly increasing $x_i$ and, for every $i<j<k$, the secant slope
from $i$ to $j$ is smaller than that from $j$ to $k$. For each line $y=ax-b$
lying below or on all points, form the column of slacks $y_i-ax_i+b$.
`ChainBound C` means that for **every** such chain of length $n$, all these
columns together have some integer width $r\le C\sqrt n$.

Given `ChainBound C` with $C>0$, any nonempty planar list admits one $U$ of
width at most $2C\sqrt n+5$ representing the evaluations of **every** affine
function nonnegative on that list. This combines lower lines, lower lines
for the reflected list and affine functions of $x$ alone. With any such
representation of width $r$, take the affine span of the rows of $U$, require nonnegative
coordinates and bound their sum from above. This gives a bounded extension
with $r+1$ inequalities. Combining the steps gives size at most $2C\sqrt n+6$.
See [`affineWidth_of_chainBound`](proof/PolygonXC/GlobalColumns.lean#L97 "PolygonXC.affineWidth_of_chainBound"), [`formulation_of_affineWidth`](proof/PolygonXC/GlobalLift.lean#L113 "PolygonXC.formulation_of_affineWidth") and [`formulation_of_chainBound`](proof/PolygonXC/Global.lean#L23 "PolygonXC.formulation_of_chainBound").

### Extracting and sharing blocks of rows

For a chain one can choose strictly increasing support slopes $s_i$ with
$d(v,a)=y_v-y_a-s_a(x_v-x_a)>0$ whenever $v\ne a$. Thus the supporting
line at $a$ touches the sample only there. For a block with endpoints $L<R$
write $X=x_R-x_L$ and $S=s_R-s_L$. Here $m,k$ are nonnegative integers.

1. **Select five blocks.** From any 14 pairs of positive spans one can select
   five in order. Index them from 0 to 4. After optionally reversing both span
   lists, put $H=X_2S_2$. At least one of three alternatives holds. The first
   requires $H\le X_4S_3$ and $H\le X_3S_4$. The second requires $X_2\le X_4$,
   $S_2\le S_1$ and $H\le X_4S_3$. The third exchanges $X$ and $S$ in the
   second. Including reversal gives six choices. See [`choose_five`](proof/PolygonXC/Choose.lean#L143 "PolygonXC.Blocks.choose_five").
2. **Repeat with the same choice.** For strictly increasing $x,s$ of length
   $n\ge 6k(10(m+2)+8)$, [`blocks`](proof/PolygonXC/Extraction.lean#L66 "PolygonXC.Blocks.blocks") finds $k$ groups of five blocks all using
   one choice. Each block has $m+2$ sample slots with first index below last.
   Every sample in an earlier block precedes every sample in a later block,
   including across groups. The middle block of each group has strictly
   increasing indices. The construction starts with $6k$ groups, each with
   ten possible middle blocks and four outer pairs of endpoints. At least
   $k$ groups share a choice by the pigeonhole principle.
3. **Scale and share.** Take any finite sequence of groups of five disjoint
   intervals, strictly ordered within and across groups, with the same
   span choice throughout. Given increasing $x,s$ (both strict) and the
   strict support property, choose any index $v_i$ in each closed middle
   interval. There are
   positive factors $\alpha_i$ such that at either endpoint $a$ of group $i$'s
   middle interval, $\alpha_i d(v_i,a)\le\alpha_j d(v_j,a)$ for every $j$.
   Apply this separately to each slot across the middle blocks. For a chain
   with these supports and separated samples, the $k(m+2)$ middle rows for
   **all** lower lines together have width $m+2+5k+1$. See [`suitable_scale`](proof/PolygonXC/Normalize.lean#L84 "PolygonXC.Frame.suitable_scale") and [`bounded_rows`](proof/PolygonXC/Extraction.lean#L122 "PolygonXC.Blocks.bounded_rows").
4. **Recurse on the remaining rows.** Put $t=\lfloor\sqrt n\rfloor$.
   For $t\ge84$, use $k=\lfloor t/16\rfloor$ and $m+2=\lfloor t/4\rfloor$.
   The drop in $84\sqrt n$ after removing the selected rows covers their
   width. Smaller chains use the identity matrix. This proves
   `ChainBound 84` in [`chain_bound`](proof/PolygonXC/Chain.lean#L69 "PolygonXC.Blocks.chain_bound").

### Why simultaneous scaling is possible

Consider positive costs $C_{ij}$ on a linearly ordered index set, with
$C_{ii}=1$. Require $C_{ad}C_{bc}\le C_{ac}C_{bd}$ for $a<b<c<d$ both for
$C$ and its transpose. For each $i<j$, require $C_{ij}\ge1$ and a positive
function $f$ that may depend on the pair. It must equal 1 up to and including
$i$. For every $i<k\le j$ it must satisfy

$$
C_{ij} f(k)\ge 1,\qquad f(k)\le C_{k\ell}f(\ell)\quad\text{for every }\ell<k.
$$

These inequalities control the cost of descending steps after an ascent.
The product of costs along every finite closed walk is at least 1, even
with repeated vertices. On a finite index set one can therefore choose a
single positive vector satisfying $\alpha_i\le C_{ij}\alpha_j$ for **all**
pairs. For the block application, these costs bound how much one may
scale a representative's slack relative to another at the two endpoints.
See [`closed_cost`](proof/PolygonXC/CyclePay.lean#L129 "PolygonXC.Cycle.closed_cost") and [`cycle_scaling`](proof/PolygonXC/Cycle.lean#L18 "PolygonXC.cycle_scaling").

### Why width cannot stay small

For a real subspace in $d$ coordinates, [`subspace_retraction`](proof/PolygonXC/LowerProjection.lean#L30 "PolygonXC.Lower.subspace_retraction") constructs a scalar function
fixing 0 and 1 that sends each vector in the subspace back into it when applied
coordinatewise. All values of the function lie in a field generated over
$\mathbb Q$ by at most $d^2/4$ real numbers. A basis in pivot form for a
$k$-dimensional subspace needs only $k(d-k)$ free entries.

For algebraically independent real $t_1,\ldots,t_n$ over $\mathbb Q$, width
$r$ for the matrix $((t_i-t_j)^2)_{ij}$ forces $4n\le(r+3)^2$. These entries
are tangent slacks on the parabola. Taking increasing samples of arbitrarily
large size shows that every constant in `ChainBound C` satisfies $C\ge2$.
Parabola samples also give, for each $n$, a polygon witness with
$4n\le(\mathrm{xc}(P)+3)^2$, a weaker bound than the one using $2n$
independent coordinates. See [`distance_lower_four`](proof/PolygonXC/Lower.lean#L103 "PolygonXC.distance_lower_four"), [`chainBound_ge_two`](proof/PolygonXC/LowerChain.lean#L66 "PolygonXC.chainBound_ge_two") and [`polygon_xc_lower_exists`](proof/PolygonXC/LowerPolygon.lean#L94 "PolygonXC.polygon_xc_lower_exists").

## What an exact menu must cover

A width-$r$ dictionary is an $n\times r$ matrix $D$ with entries in $[0,1]$.
It produces vectors $Da$ with $a\in[0,2]^r$. For a budget $j\ge1$, choose a
nonempty menu of at most $j$ dictionaries. Each target may choose **one**
dictionary from that menu and its own coefficients. The menu error $W_j$ is
the infimum over menus of the worst distance of a target to its nearest
available output, in the maximum norm. The adaptive error $W_\infty$ measures
worst distance to the closure of all outputs when the dictionary can be
chosen freely for each target. Write $\Gamma=W_1-W_\infty$.

For any real matrix $A$ with $m\ge1$ columns the targets are its columns.
The value $W_j(A)$ equals the distance of the ordered tuple of columns to
the compact set of all tuples obtained by assigning each column to one of
$j$ dictionaries with its own coefficients. Hence zero error is equivalent
to **exact simultaneous representation**. Also, for $n>0$, any family of
width $r$ in the earlier sense with entries at most 2 can be normalized into
one bounded dictionary of that width, even for an infinite column set.
See [`menuValue_eq`](proof/PolygonXC/Strategies.lean#L67 "PolygonXC.Dictionary.menuValue_eq"), [`menuValue_zero_iff`](proof/PolygonXC/Strategies.lean#L116 "PolygonXC.Dictionary.menuValue_zero_iff") and [`normalized`](proof/PolygonXC/Strategies.lean#L120 "PolygonXC.Dictionary.normalized").

### Rank at most three

Fix a column count $m\ge1$, a width $r\ge0$ and a budget $j\ge1$, all integers.
`Universal m r j` means that for **every** positive row count $n$ and **every**
real $n\times m$ matrix with entries in $[0,1]$ and ordinary rank at most three,
there exists an exact menu. The menu can depend on the whole matrix.

* **Sufficient.** For any integer $k\ge0$ with $m\le jk$, width
  $r\ge168\sqrt k+5$ suffices. To see the connection with polygons, every
  nonnegative matrix of rank at most three has planar column parameters
  $(x_\ell,y_\ell)$ and scales $s_\ell\ge0$ such that
  $A_{i\ell}=s_\ell(a_i x_\ell+b_i y_\ell+c_i)$. Each row's affine function
  is nonnegative on all parameters. Partition the columns into at most $j$
  groups of at most $k$ columns. Within a group, apply the affine width
  bound to the parameters, transpose the factorization, absorb the scales
  into the coefficients and normalize.
  See [`planar_of_rank`](proof/PolygonXC/Rank.lean#L29 "PolygonXC.planar_of_rank") and [`rank_three`](proof/PolygonXC/Competition.lean#L17 "PolygonXC.Dictionary.rank_three").
* **Necessary.** Universality implies $8m\le j(r+3)^2$. For every $m\ge1$
  there is a **single** $2m\times m$ matrix in this class for which exactness
  implies that inequality for every width and every positive budget.
  This leaves a gap between the sufficient and necessary bounds.
  See [`generic_menu_lower_exists`](proof/PolygonXC/LowerMenu.lean#L64 "PolygonXC.Dictionary.generic_menu_lower_exists") and [`generic_necessary`](proof/PolygonXC/LowerMenu.lean#L72 "PolygonXC.Dictionary.generic_necessary").

### Positive error under perturbations

Suppose $A$ has $m\ge1$ columns, entries in $[0,1]$, and $W_j(A)>0$ for
$r,j\ge1$. There is a $\delta>0$ such that every real matrix $B$ of the
same shape with $|A_{i\ell}-B_{i\ell}|\le\delta$ for every entry satisfies
$W_j(B)\ge W_\infty(B)+\delta$ and $\Gamma(B)\ge\delta$ at width $r$.
This stability statement imposes no rank condition. See [`robust`](proof/PolygonXC/Stability.lean#L30 "PolygonXC.Dictionary.robust").

For each $m\ge1$, a single $2m\times m$ example of rank at most three with
entries in $[0,1]$ has zero adaptive error, positive menu error and this
stability property for **all** $r,j\ge1$ with $j(r+3)^2<8m$.
For each $n\ge1$ there is also a square $n\times n$ example in the same
class with these conclusions whenever $j(r+3)^2<4n$ and $r,j\ge1$.
The radius may depend on the width and budget. See [`generic_obstruction`](proof/PolygonXC/LowerMenu.lean#L78 "PolygonXC.Dictionary.generic_obstruction") and [`obstruction`](proof/PolygonXC/Stability.lean#L61 "PolygonXC.Dictionary.obstruction").

## The tangent curve and finite attainment

For a list of $n>0$ real samples $t_0,\ldots,t_{n-1}$ define

$$
v(u)_i=\frac{(t_i-u)^2}{(1+t_i^2)(1+u^2)},\qquad u\in\mathbb R.
$$

The curve is the image of $[t_0,t_{n-1}]$ under $v$, compact for any list.
The finite tangent matrix has columns $v(t_\ell)$. If the samples are algebraically
independent over $\mathbb Q$, exact representation of this matrix for $j\ge1$
forces $4n\le j(r+3)^2$. When the samples are also strictly increasing all of
these columns belong to the curve, so $j(r+3)^2<4n$ forces positive error
on the curve. See [`compact_curve`](proof/PolygonXC/Curve.lean#L33 "PolygonXC.Dictionary.compact_curve"), [`tangent_lower`](proof/PolygonXC/Capacity.lean#L25 "PolygonXC.Dictionary.tangent_lower") and [`curve_positive`](proof/PolygonXC/Adaptive.lean#L58 "PolygonXC.Dictionary.curve_positive").

Now suppose the samples are **strictly increasing**. For every fixed width
$r\ge1$, the adaptive error is zero and $W_j$ on the entire curve tends to
zero as $j\to\infty$. Compactness lets a finite menu approximate the curve
to any positive tolerance. See [`curve_adaptive`](proof/PolygonXC/Adaptive.lean#L18 "PolygonXC.Dictionary.curve_adaptive") and [`curve_convergence`](proof/PolygonXC/Adaptive.lean#L38 "PolygonXC.Dictionary.curve_convergence").

For $n\ge2$ the exact threshold is $r=\min(n,3)$, with no algebraic
independence hypothesis. In detail, [`exact_threshold`](proof/PolygonXC/Threshold.lean#L47 "PolygonXC.Dictionary.exact_threshold") gives both directions.

* **Below the threshold**, $1\le r<\min(n,3)$, every finite budget $j\ge1$
  gives strictly positive error despite convergence to zero. Width one fails
  for $n\ge2$ because each dictionary's outputs lie on a single ray, and
  one can choose $j+1$ curve points on distinct rays. For $n\ge3$, any
  three distinct parameters give three linearly independent vectors, so
  $j$ dictionaries of width two cannot cover $2j+1$ such points. In both
  cases the finite test set already has positive error by compactness. See [`width_one_positive`](proof/PolygonXC/One.lean#L50 "PolygonXC.Dictionary.width_one_positive") and [`width_two_positive`](proof/PolygonXC/Two.lean#L61 "PolygonXC.Dictionary.width_two_positive").
* **At or above the threshold**, every $j\ge n-1$ gives zero error. For
  $n=2$ the identity dictionary suffices at width two. The local construction
  works for any nonempty list of samples in any order. If $r\ge3$ and
  $a<b$ with no sample in $(a,b)$, one dictionary covers all $v(u)$ for
  $u\in[a,b]$. The mixed Bernstein coefficient $(t_i-a)(t_i-b)$ is
  nonnegative in every row. For the strictly increasing sample list apply
  this construction between consecutive samples. See [`adjacent_dictionary`](proof/PolygonXC/Bernstein.lean#L33 "PolygonXC.Dictionary.adjacent_dictionary") and [`width_three_exact`](proof/PolygonXC/Bernstein.lean#L83 "PolygonXC.Dictionary.width_three_exact").

There is a second way to trade width for budget. Under `ChainBound C` with
$C>0$, strictly increasing samples and $j\ge1$, the inequalities $n\le jk$
and $r\ge C\sqrt k+6$ for an integer $k\ge0$ suffice for zero curve error.
The proof splits the parameter range into $j$ intervals with at most $k$
interior samples apiece, using one dictionary per interval.
For every $n\ge2$ one can choose **one** strictly increasing, algebraically
independent list witnessing compactness, adaptive error zero and convergence
for every positive width, strict positivity at width one for every positive
budget, the $4n$ obstruction and this upper bound with $C=84$.
See [`exact_curve`](proof/PolygonXC/Curve.lean#L67 "PolygonXC.Dictionary.exact_curve") and [`curve_profile`](proof/PolygonXC/Competition.lean#L26 "PolygonXC.Dictionary.curve_profile").

## Sources and scope

* Minrui Xu's [paper, version 1](https://doi.org/10.5281/zenodo.25666351)
  is the source of the results formalized here. The [published Lean snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/fb39ea540f57f26c4fd22ac386cad83e9af86ec9/PolygonXC)
  supplies the original proofs.
* Kwan, Sauermann and Zhao's [Extension complexity of low-dimensional polytopes](https://doi.org/10.1090/tran/8614)
  states the motivating conjecture after Theorem 1.3. This project proves
  its planar case. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/685248b9d6c7d694d8f07fa39723ebd7d4c32768)
  supplies the conjecture statement, polygon predicates, orientation and
  dimension instances, and bounded linear extension model used here.
* Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336)
  supplies the general framework for comparing fixed, finite-menu and
  adaptive errors. The two included modules are [Basic](proof/StructureCompetition/Basic.lean)
  and [MenuError](proof/StructureCompetition/MenuError.lean). The matrix and
  curve results specialize this framework to bounded dictionaries.

## Lean package and verification

The 64 original modules match the source hashes for the DOI archive, the
original strict and fresh verification record, and the checked revision
`8e6111dbd4739224b71365a942ced66514490c6c`. The toolchain is Lean 4.37.1
with Mathlib `58f6e1ab`.

The Mathlib-only Challenge contains 43 original theorem declarations with
placeholders confined to that file. The [proof-side core](proof/PolygonXCStatementCore.lean)
relocates 65 original transparent definitions and notation. The original
proof bodies and statements are preserved. Inside `mark`, an explicit
Mathlib proof of a `Fin` index bound replaces a private helper generated
by `omega`. A separate literal `rfl` equality checked the original expression.

The original verification used `leanchecker --fresh` on 64 modules. All
66 adapted proof modules (64 original modules, core and solution) passed
local compilation with `--trust=0` and warnings as errors, and independent
stock `leanchecker`. The audit confirmed 93 required proof dependencies
and only `propext`, `Classical.choice` and `Quot.sound` at the 43 roots.
The complete Challenge and Solution exports were hash-verified at
157,699,305 and 259,807,118 bytes respectively. Stock `LeanExport` parsed
30,285 and 41,268 declarations. Both `Lake.Check.compareAt` and
`Lake.Check.checkAxioms` passed on those exports.

The responsible author has confirmed authority to release the code,
including the two monograph modules, under Apache-2.0 with original
attribution and prior licensing preserved. The article retains CC BY 4.0.
See [license scope](LICENSE-SCOPE.md), the [Formal Conjectures license](LICENSE-FormalConjectures)
and the [metadata and AI disclosure](formalization.yaml).
