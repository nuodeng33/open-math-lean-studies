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
* [SparseStrict](Lean/RA18/SparseStrict.lean) proves `RA18.Weight.original_iff_unit` and `RA18.Weight.original_iff_strict`. At this stage $r=3$ leaves four, five or six weighted rows. The complement argument below eliminates four and five. The reduction puts no uniform bound on the number of copies used to recover an unweighted instance. The remaining systems still depend on real parameters.

[Independent AI review of this reduction](review-sparse.md)

## A least-rank obstruction would have few rows and many active constraints

For $A,w$ define the slack $g_S(x)$ to be the selected sum of squares minus the weighted sum of squares in the preceding test. Call a system obstructed if every $r$-set has a nonzero witness with $g_S(x)\le0$. The strict total weight bound matters here. Such a witness can give equality.

[ComplementBalance](Lean/RA18/ComplementBalance.lean) gives a necessary and sufficient counterexample format. Failure of the unrestricted real conjecture would give a least failing rank $r$ and a minimum-cost obstruction with independent outer products, total mass below one and

$$
3\le r,\qquad 2r\le N\le r(r+1)/2.
$$

The minimum is over **all finite row counts at that rank**, including those larger than the support bound.

1. [SparseBoundaryCompact](Lean/RA18/SparseBoundaryCompact.lean), [SparseBoundaryDrop](Lean/RA18/SparseBoundaryDrop.lean) and [SparseMinimum](Lean/RA18/SparseMinimum.lean) give attainment. The closed conditions use bounded auxiliary witnesses. A nonzero row with zero limiting weight allows restriction to its kernel, lowering the rank, which contradicts minimality of the failing rank. Zero rows of zero weight can be removed.
2. [SparseSplit](Lean/RA18/SparseSplit.lean) and [SparseSplitCount](Lean/RA18/SparseSplitCount.lean) split one row into two oppositely perturbed copies of half the mass. For each label $i$, consider sets $S$ containing $i$ with positive semidefinite, singular slack such that every nonzero null vector has nonzero $i$-th row evaluation. These effective contacts have one-dimensional null spaces. Their null lines span the whole input space for **each** $i$. Otherwise the perturbation followed by a compensating rescaling lowers the cost. There are at least $r$ effective contacts at every label and at least $N$ such sets overall.
3. [ComplementSpace](Lean/RA18/ComplementSpace.lean) pairs $A$ with any full basis matrix $B$ of the kernel of $A^\top\operatorname{diag}(\sqrt{w_i(1-w_i)})$. [ComplementIdentity](Lean/RA18/ComplementIdentity.lean) and [ComplementContact](Lean/RA18/ComplementContact.lean) transfer a winning $S$ to a winning complement. Interpolation gives an exact sum of squares for the difference of the two slacks. A null witness transfers to a null witness with exactly the same zero labels. If $N<2r$, the complement would give an obstruction at the smaller rank $N-r$. At $N=2r$ both partners have independent outer products and attain the same minimum.
4. [ComplementEnds](Lean/RA18/ComplementEnds.lean) verifies the original inverse norm bound for **every** $1\le r<n$ with $\min(r,n-r)\le2$. At rank three only the six-label **weighted** test remains. Its resolution would also settle every case of corank three. The proof in the package is conditional for that next rank.

The small ranks and weighted complementation have prior literature. See [Sun on two columns](https://arxiv.org/abs/2611.34506) and [Holden on weighted duality](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/references/holden-ra18-2026-09-13/manuscript/ra18.tex). The unrestricted real conclusion is still open in this branch.

## A unit-vector test at each remaining size

[UnitModel](Lean/RA18/UnitModel.lean) sharpens the reduction. It suffices to check ordinary unit vectors in $\mathbb R^r$ with independent outer products, $3\le r$, $2r\le N\le r(r+1)/2$, and arbitrary strictly positive weights of sum one. For each such system one set of $r$ rows must dominate the weighted covariance in every direction. In particular the **six unit vectors with variable weights** test is equivalent to the all-row-count weighted problem at rank three.

* [TightMin](Lean/RA18/TightMin.lean) chooses a minimum obstruction having the fewest tight sets for fixed rows. Choose one nonzero null witness $x_S$ on each tight set. A direction of change in the weights that does not increase total mass and increases no tested slack must be neutral at every chosen witness. Otherwise a small change would decrease the minimum or remove a tight set.
* [StrictAlternative](Lean/RA18/StrictAlternative.lean) strictly separates a linear image from the simplex. This gives **positive** coefficients $p_S$ with $\sum_S p_S(a_i^\top x_S)^2=1$ for every row $i$. The effective contacts already span the input space. Thus $\sum_S p_S x_Sx_S^\top$ is positive definite.
* [UnitRows](Lean/RA18/UnitRows.lean) uses this form to change the coordinates of every row by the same invertible matrix. The intermediate weights can change at fixed total cost when choosing the fewest tight sets. Independently making each old row a unit vector would lack this justification.
* [UnitPair](Lean/RA18/UnitPair.lean) minimizes the count across all extremal systems at the same balanced size. Complementation preserves that count. Two separate invertible changes of coordinates then make both paired families unit vectors for the same positive weights. The theorem `three_iff_pair` gives an exact failure test at rank three with no remaining optimization over other ranks or row counts. It does not produce data satisfying that test.

## Which contacts could occur together?

In any positive-weight obstruction of total mass below one, every set of $r+1$ labels admits a deletion with a strictly negative slack direction. By complementation, every set of $r-1$ labels admits an extension with a strictly negative slack direction. Through a weakly winning $r$-set, every row and every column of the single exchange table therefore contains a strict loss.

[SparseClique](Lean/RA18/SparseClique.lean) normalizes the common slack if all deletions win. A real sign argument in [SparseCliqueEnergy](Lean/RA18/SparseCliqueEnergy.lean) and [SparseCliquePair](Lean/RA18/SparseCliquePair.lean) then forces total weight at least one. [SparseCliqueExchange](Lean/RA18/SparseCliqueExchange.lean) combines this exclusion with contact counting. At minimum cost, each prescribed outside label appears in an effective contact that brings in at least two new labels. [CliqueComplement](Lean/RA18/CliqueComplement.lean) also gives a prescribed multiple exit for balanced extremal systems.

See the AI source reviews of [the deletion and extension tests](review-clique.md) and [unit normalization and pairing](review-unit.md).

## Exact menu threshold for the contact directions

Under the minimum-obstruction hypothesis, fix a label and take its effective null lines as strategies. Choose up to $j$ lines before a unit input is revealed, then use the nearest point on their union. For every norm differentiable away from zero, the optimal worst-case distance drops strictly below one **exactly at** $j=r$.

$$
1\le j<r \ \Longrightarrow\ W_\infty<1=W_j,\qquad
j\ge r\ \Longrightarrow\ W_j<1.
$$

[LineMenu](Lean/RA18/LineMenu.lean) uses the smooth-norm criterion in Chapter 7, §7.3.2 of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). It extracts a basis and uses the finite covering theorem for the upper direction. [ContactSpan](Lean/RA18/ContactSpan.lean) identifies each line with the whole zero set of the corresponding slack. [ContactMenu](Lean/RA18/ContactMenu.lean) applies the result to the actual extremal constraints, including the Euclidean specialization. The axiom audit also follows the proof terms to [NormRobustness](../StructureCompetition/Lean/StructureCompetition/NormRobustness.lean) and [FiniteCover](../StructureCompetition/Lean/StructureCompetition/FiniteCover.lean).

These distances measure approximation of input directions. They give a necessary property of any least-cost obstruction. The threshold alone does not imply a counterexample, and it does not express the inverse norm of a selected row block.

Separate AI source reviews cover [attainment and contact spanning](review-contacts.md), [weighted complementation](review-complement.md) and [the contact menu](review-menu.md).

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
