# RA-18 · Real row selection

**Partial results.** The unrestricted real [GTZ conjecture](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/RA-18/README.md) remains unresolved here. [Model.lean](Lean/RA18/Model.lean) defines the target as `RA18.Original`. It uses real isometries, exactly $r$ distinct rows, nonzero determinant and the Euclidean operator norm of the inverse.

## How large would a weighted obstruction have to be?

For each $r\ge1$, consider real row vectors $a_i\in\mathbb R^r$ spanning the space, with positive weights adding to one. Require one $r$-set $I$ for which

$$
\forall x\in\mathbb R^r,\qquad
\sum_i w_i(a_i^\top x)^2\le\sum_{i\in I}(a_i^\top x)^2 .
$$

The unrestricted real conjecture is equivalent to this test at every rank, even when the test is restricted to $r<N\le r(r+1)/2$ rows with linearly independent outer products $a_i a_i^\top$. One can instead use weights of total mass strictly below one and ask for strict inequality at every nonzero $x$. The row set stays fixed across directions in both formulations.

* [WeightModel](Lean/RA18/WeightModel.lean) recovers the original threshold with uniform weights. In the other direction, [WeightCopies](Lean/RA18/WeightCopies.lean) dominates strict budgets by integer repetitions. Whitening preserves repeated rows, so nonsingularity forces distinct labels in the original system. [WeightEquiv](Lean/RA18/WeightEquiv.lean) uses the finite collection of losing witnesses to close the endpoint.
* [SparseSupport](Lean/RA18/SparseSupport.lean) eliminates linear dependences while preserving the full covariance and never increasing total weight. [SparseModel](Lean/RA18/SparseModel.lean) counts its independent entries, including the diagonal. [SparseEquiv](Lean/RA18/SparseEquiv.lean) lifts the selection to the original labels.
* [SparseStrict](Lean/RA18/SparseStrict.lean) proves `RA18.Weight.original_iff_unit` and `RA18.Weight.original_iff_strict`. The case $r=3$ leaves four, five or six weighted rows. The reduction puts no uniform bound on the number of copies used to recover an unweighted instance. The remaining systems still depend on real parameters.

[Independent AI review of this reduction](review-sparse.md)

## Which choices are indispensable?

For every $r$-set $I$ let $S_I(d)$ contain the real $n\times r$ matrices for which the selected square block has least singular value at least $d$. Targets are isometries. The distance to $S_I(d)$ uses the operator norm in the **ambient matrix space**, so a repair need not remain an isometry.

For $0\le d$, the best worst-case error $W_j$ among menus of at most $j$ row sets satisfies

$$
W_j=d \quad\text{for}\quad 1\le j<\binom nr.
$$

A coordinate isometry supported on any omitted $I$ has a singular block at each remaining choice. Conversely a polar factor gives a repair of cost at most $d$. See [Polar](Lean/RA18/Polar.lean), [Repair](Lean/RA18/Repair.lean) and [Competition](Lean/RA18/Competition.lean).

At $d=1/\sqrt n$, the full menu has value zero **if and only if** the conjecture holds at $(n,r)$. The proof leaves that last value open. In particular the calculation for proper menus gives no positive lower bound for the full menu.

The proofs in `RA18.incomplete` and `RA18.last_value` use finite-menu attainment and closed-neighborhood covering from the [Lean companion](../StructureCompetition/Lean) to [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) by Minrui Xu and Zemao Wang. The audit checks these theorem dependencies in the proof terms.

## A separate obstruction for a scalar construction

Let $f$ be a nonzero real linear functional on a subspace $V$ of a finite real coordinate space. Put
$X=\{x\in V:f(x)=1\}$ and $Y=\{y:\langle x,y\rangle=f(x)\text{ for all }x\in V\}$. Call a feasible point basic if its zero coordinates uniquely determine it in its own affine space. For strictly positive weights,

$$
\min_{x\ \mathrm{basic\ in}\ X}\sum_i w_i x_i^2
\quad\min_{y\ \mathrm{basic\ in}\ Y}\sum_i y_i^2
\ \le\ \sum_i w_i .
$$

[Product](Lean/RA18/Product.lean) proves this via simultaneous prices, a dominated extension and sign-preserving support reduction. Thus a construction requiring both basic minima to have a product strictly above the weight sum cannot work. The two minimizers are independent. This does not supply a common basis controlling every direction of a real frame.

## Reproduction

Use Lean 4.37.1 and the committed package revisions. From `GTZ/Lean` run

```sh
lake exe cache get
python verify.py --fresh
```

An existing clean dependency cache can be supplied as `--packages PATH` pointing at a Lake packages directory. The verifier builds the dependency closure into an empty directory with `--trust=0`, checks the axiom inventory and selected proof dependencies, replays all project modules, and, with `--fresh`, replays the root including imports from an empty kernel environment. See the [verification output](verification.txt) and the [MIT notice](Lean/FixedPointTheorems/NOTICE.md) for the fixed point dependency.

Research lead · Minrui Xu. OpenAI Codex assisted with mathematics, formalization and automated checks. The log records local machine verification. Human peer review and priority are not claimed.
