# FixedXC geometry and dictionary menus

## Scope and finding

This independent AI-assisted source review traced the menu results through the local PolygonXC and
StructureCompetition definitions. It also examined the geometric interpretation of the facet, weak
chart and separated moment-curve results. I found no substantive gap in these arguments under their
stated hypotheses. I did not rerun Lean, audit every imported proof or assess priority.

## What the error measures

`Library.error` in `Attainment.lean` uses `StructureCompetition.W` with the strategy from
`PolygonXC.Strategies`. A nonempty menu fixes at most $j$ dictionaries in advance. Each target can
choose one dictionary and its own coefficient vector. The entries of a dictionary of width $w$ lie
in $[0,1]$, the coefficients lie in $[0,2]$, and the metric is the coordinate sup norm.

For $j\ge 1$, padding a nonempty menu with repetitions and forgetting duplicate slots preserve its
attainable outputs. The proof of `attain` uses closed cover conditions in a compact parameter space
and compact coefficient boxes. Hence zero optimal error gives an actual simultaneous cover,
including for an infinite compact target. A budget of zero has no admissible nonempty menu.

## Dimension, witnesses and rates

- **Exact threshold.** For a nonempty compact convex target $K\subseteq[0,1]^n$, let
  $s=\dim\operatorname{span}K$. A finite exact menu exists precisely when $w\ge s$. A convex set
  covered by finitely many linear subspaces lies in one of them. Conversely, `finite_conic_menu`
  fixes a normalized pivot whenever a subspace has a nonzero point in the cube. The minimum ratio
  leaves a nonnegative residual in a proper coordinate slice, even when the amount subtracted is
  zero. The sufficient budget is $\max(n,1)^{\max(w-1,0)}$. Width zero outputs only zero, so it
  suffices exactly for $K=\{0\}$. This covers ambient dimension zero.
- **Convexification.** For a matrix with at least one column and all entries in the unit interval,
  `Library.profile` preserves the entire one-dictionary error curve under convexification. The
  threshold for the hull is ordinary matrix rank. Multiple dictionaries can behave differently. Two
  coordinate unit vectors admit an exact width-one menu of size two, while their segment has span
  dimension two and positive width-one error at every finite budget.
- **Finite witnesses.** For $1\le w<s$, `MenuSample` avoids finitely many low-dimensional spans at
  each insertion. Each dictionary of width $w$ can then cover at most $w$ sample points exactly.
  Conversely, any $jw$ cube points fit into $j$ dictionaries by storing them directly. Thus
  `smallest_witness` gives a minimum of $jw+1$ for strictly positive error. The points may lie
  anywhere in the convex target. For each prescribed positive sample size, one sample works for
  every positive budget at the chosen width.
- **Sharp decay.** `Library.sharp_decay` bounds $j E_j^{s-w}$ above and below by positive constants
  for every $j\ge 1$, where $E_j$ is the optimal error and $1\le w<s$. Equivalently, the decay has
  order $j^{-1/(s-w)}$. The lower constant can depend on $K$ and $w$. The error is positive at every
  finite budget and tends to zero, the adaptive error for positive width. In `LibraryPackingGrid`
  the separated points are **dilations** of convex combinations, with dilation at most $sq$.
  If $qE_j$ is small, the $q^s$ points require distinct rounded codes among at most $j(Cq)^w$
  possibilities. This is why the linear dimension applies on an affine hyperplane. The
  upper bound keeps $w-1$ generators and rounds the remaining coefficient ratios downward, leaving
  $s-w$ grid coordinates. Normalization stays within the coefficient cap. The upper bound alone also
  applies to nonempty nonconvex compact cube targets of span dimension at most $s$.
- **Long menus.** `long_at_threshold` fixes $w\ge 3$ and a proposed budget $j\ge 1$, then constructs
  a target depending on both. Starting from a matrix of rank at most three, the proof adds
  coordinate vectors until the span has dimension $w$. The positive-error obstruction survives
  enlarging the target and taking its hull. The ambient dimension grows. Each resulting polytope has
  a finite exact menu at width $w$. The required budget cannot be bounded in terms of $w$ alone.

## Geometric checks

- **Relative facets.** `GeometricFacets` counts distinct nonempty maximal proper exposed faces.
  Finiteness follows from traces on the finite generating list. Each point of the affine span
  outside the hull violates some facet inequality. Every geometric facet is detected by a row of any
  presentation. Redundant inequalities and repeated generators are allowed. A singleton has zero
  such facets. `geometric_extension_iff` compares a facet budget $m$ with existence of a bounded
  nonempty formulation using $k\le m$ inequalities, free equations and an exact linear projection.
  For a nonempty finite hull in ambient dimension $d$ with $N$ relative facets, the geometric projection
  bound is $2N^{1-\eta}$ with $\eta=\text{gain}(d+1)>0$. The proof handles $N=0$ separately.
- **Weak charts.** Each chart fixes one signed four-coordinate row model for all columns, with all
  increasing maximal minors of one weak sign. The matrix must be entrywise nonnegative for the width
  bound. Choosing one occurrence of each row before summing chart costs handles overlaps and gives
  $337\sqrt{tn}$ for $t$ charts and $n$ rows. Zero rows and vanishing maximal minors are allowed.
  For the family of all valid affine tests in three dimensions, `weakCharts_iff` recovers the
  homogeneous sublists by shifting local tests and subtracting constants. The pentagonal prism obstruction
  rules out one chart for any generating list of that body. The ten generators in `Prism.exact_two` attain
  two. The obstruction is specific to this type of chart. No uniform chart count for all spatial
  polytopes follows.
- **Separated samples.** `Direct.moment_range` fixes $d\ge 2$ and $Q>1$. For each $n\ge 2$ there are
  positive moment-curve parameters with strict ratio gaps exceeding $Q$ and complexity between
  $2\sqrt n-3$ and $C(d,Q)\sqrt n\log n$. Projection to the parabola preserves the formulation
  budget, and algebraic independence supplies the lower bound. The upper bound holds for every
  sample satisfying the weak gap inequality. The lower bound concerns selected samples.
