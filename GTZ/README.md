# RA-18 · Real row selection

**Partial results.** The unrestricted real [GTZ conjecture](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/RA-18/README.md) remains unresolved here. [Model.lean](Lean/RA18/Model.lean) defines the target as `RA18.Original`. It uses real isometries, exactly $r$ distinct rows, nonzero determinant and the Euclidean operator norm of the inverse.

## One moment condition for the entire real problem

For an $n\times r$ real isometry $V$, give an adversary one nonzero vector $f_S$ supported in **each** $r$-element subset $S$ of the row labels. Set $e_S=\|V^\top f_S\|^2$. The response chooses coefficients $p_S\ge0$ **after** the entire table is specified. Its score and constraints are

$$
 \sum_S p_S e_S,\qquad \sum_S p_S f_{S,i}^2\le1\quad(1\le i\le n).
$$

The response coefficients need not sum to one. The same coefficients have to control every coordinate. Multiplying any test by a nonzero scalar can be offset by rescaling its coefficient.

[MixtureOriginal](Lean/RA18/MixtureOriginal.lean) proves the following.

* **All ranks.** The real conjecture holds if and only if every table admits a response of score one. It suffices to use $3\le r$, $2r\le n\le r(r+1)/2$. One can require at most $n$ positive coefficients. These $n$ labels index a weighted compression. The unweighted instance recovered from a violation may have many more rows.
* **Rank three.** There is a common threshold $0<t\le1$. For every isometry of rank three of any positive row count and every table, a response with at most as many entries as rows reaches $t$. **One** six-row isometry and **one** table on the twenty triples cap **every** response at $t$, even allowing all twenty coefficients. The bound is attained. The equality $t=1$ is equivalent to the original assertion at rank three for all row counts above three. Its truth is open here.

### How the two book arguments enter

The change in quantifiers uses the idea from §9.8 of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). Fixing the whole table makes coordinate pricing a finite linear game. The proof in [MixtureGame](Lean/RA18/MixtureGame.lean) and [MixtureTable](Lean/RA18/MixtureTable.lean) uses a finite separation theorem and reduces positive coefficients of shifted loss vectors to independent support. In the opposite direction, a price at which every candidate fails gives a separate witness for each subset at that **same** price. The fixed-frame equivalence is with all positive price vectors of total at most one. Neither player must use the same response for different inputs.

There is also an exact application of §10.10. At level $b>0$ use the closed cone of lines through

$$
 (f_S,\sqrt{e_S/b}) \quad\text{and}\quad (\mathbf e_i,0).
$$

The extra coordinate is indexed by `none` in Lean. The second group supplies diagonal slack. A score of $b$ is attainable if and only if the book's second-moment cone of these directions contains a matrix with every diagonal entry one. The code requires spanning. If all projected energies vanish, the cone fails to span and both tests fail. [MixtureLift](Lean/RA18/MixtureLift.lean) proves spanning as soon as one energy is positive. [MixtureMoment](Lean/RA18/MixtureMoment.lean) and [MixtureCritical](Lean/RA18/MixtureCritical.lean) prove the equivalence using the book's `Cone.finite_moments`, trace-pairing and moment-construction theorems. The number of book atoms can exceed $n$. The separate game argument recovers the $n$-entry bound on the original table.

[MixtureLevel](Lean/RA18/MixtureLevel.lean) and [MixturePrice](Lean/RA18/MixturePrice.lean) transfer the game back to a minimum weighted obstruction. At its price, any strictly losing family of row choices would still lose after a small price decrease. This gives the lower guarantee, including the endpoint. For the upper certificate, choose one weakly failing test for every subset at the minimizing frame and sum the inequalities against any response. [Independent AI source review](review-mixture.md)

### Infinitely many distinct responses at one fixed isometry

[MixDemand](Lean/RA18/MixDemand.lean) proves `Mixture.six_infinite` unconditionally at the same unknown threshold. Fix one minimizing isometry $V$ of shape $6\times3$. Use **unit directions** $\hat f_S=f_S/\|f_S\|$. A preassigned nonnegative vector $q\ne0$ of relative coefficients succeeds at level $t$ precisely when
$$
 t\max_i \sum_S q_S\hat f_{S,i}^2
 \ \le\ \sum_S q_S \|V^\top\hat f_S\|^2.
$$
This allows the best common positive rescaling of the coefficients after the table is seen.

There is a single table and a continuous path starting there, obtained by multiplying one coordinate of every test by $1+s^2$. For **every** $N$ and every $\delta>0$, one can choose $N+1$ parameter values in $(0,\delta)$ whose sets of successful probability vectors are pairwise disjoint and nonempty. Consequently any $N$ preassigned relative vectors miss a table in this list. Each individual table still admits a response using at most six of the twenty entries. A program allowed to change its relative coefficients with the input is outside the lower bound.

To see the mechanism, choose a weakly failing test on each subset at the minimizing price $d$, using a strict failure where possible. Equality of the total score forces all coordinate loads to agree. Since $\operatorname{tr}(VV^\top)=3>t$, pick a coordinate with $(VV^\top)_{ii}>d_i$. No failing direction can be supported on this coordinate alone. The tilt increases its normalized load for each test detecting it and never increases any other load. For a tight test the derivative of the excess over the priced energy vanishes. Thus one sufficiently small deformation defeats **all** previously successful laws. [MixPacking](Lean/RA18/MixPacking.lean) uses compactness of the probability simplex and closedness of the success graph to repeat the exclusion against any finite list of earlier sets.

[Independent AI source review](review-demand.md)

## Which prices do six choices determine?

For a fixed isometry $V$ and menu $T$, maximize the total of a real vector $d$ subject to
$$
 (VV^\top)_{SS}\succeq\operatorname{diag}(d_S)\quad(S\in T).
$$
At a global minimum obstruction with $n$ labels, a menu of $n$ tight choices uniquely recovers its price vector, even among competitors with negative coordinates. This follows from a nonnegative combination of squared contact readings giving the all-ones vector. Equality of total price forces equality on each retained test. Perturb a test in a coordinate it detects to recover that price. The recovery operation uses mathematical unique choice. It makes no runtime guarantee.

[Decoder.failure_iff](Lean/RA18/SparseDecode.lean) still tests obstruction against the **full** family after price recovery. [Decoder.original_three](Lean/RA18/SparseDecodeThree.lean) needs six labels and six listed triples for recovery. [Decoder.threshold](Lean/RA18/SparseDecodeNear.lean) shows that a menu doing this can miss nearby instances of lower price. [Independent AI source review](review-decoder.md)

[Decoder.six_fall](Lean/RA18/SparseFall.lean) proves a further sensitivity statement. There is a six-triple menu uniquely recovering the minimum price for which arbitrarily small changes of the scaled matrix give a common upper bound strictly below $t$ on the sums of **all** simultaneously feasible prices. This also holds for the whole original contact list. The perturbed matrix has full column rank. The result means that for each price above that bound at least one listed constraint fails. The original obstruction would require a single price defeating every selection. [Independent AI source review](review-fall.md)

### A common change of prices for seven contacts

[Shear.seven](Lean/RA18/SparseShear.lean) is a necessary test when six independent row outer products give a minimum with exactly seven tight triples. Choose any two of the seven contacts. The theorem supplies a nonzero rank-one row motion $A(s)=A+s b h^\top$. On the first two contacts $h$ annihilates the chosen null witnesses. On the other five $b$ annihilates their selected readings. The vectors may depend on the chosen pair.

Write $M=A^\top\operatorname{diag}(d)A$. For any common $k$ such that each of the latter five contacts $S$ admits a vector $v_S$ with
$$
 k\le v_S^\top M v_S-\|A_Sv_S-b_S\|^2 ,
$$
one can realize $M-s^2 k hh^\top$ with the moved rows and a **single positive price vector** for sufficiently small real $s$. All original selections remain without strict success. Interpolation always permits $k=0$.

In the original outer-product basis write $L,Q$ for the first two coefficients of the moved moment map $I+sL+s^2Q$, and $R$ for the coordinates of $hh^\top$. The first-order coefficient of the new total price vanishes and the quadratic coefficient satisfies
$$
 \mathbf1^\top Ld=0,\qquad \mathbf1^\top(L^2d-Qd-kR)\ge0 .
$$
This gives one test for each of the 21 choices of a pair. We have no proof that some test must fail. [Independent AI source review](review-shear.md)

## Intrinsic competition near the rank-three threshold

[ExcessInstances](Lean/RA18/ExcessInstances.lean) proves the following unconditional statement, `RA18.Weight.Excess.six_competition`. There is a full-rank real system of six labels in dimension three with positive weights of minimum obstructed total mass $t\le 1$. At least **seven of the twenty triples** weakly dominate its covariance. Each such triple has a null direction. The identity
$$
t=1\quad\Longleftrightarrow\quad
\text{every real isometry of rank three with more than three rows satisfies the GTZ bound}
$$
leaves the value of $t$ open. If the rank-three bound holds, a repeated simplex attains the minimum. If it fails, the least failing rank and support reduction provide a minimum on six labels.

There is a stronger local assertion. In **every** neighborhood of this minimum one can choose a compact truncated ball $K$ with nonempty interior, made up of full-rank systems with positive weights of total mass strictly below $t$. Every point of $K$ has a strict winner. Every menu of at most six triples misses some interior point of $K$, even when weak success is enough. The same $K$ works against all menus. The missed point is allowed to depend on the menu.

### Precisely which representation changes are covered?

In [ExcessGraph](Lean/RA18/ExcessGraph.lean) the program space is the disjoint union over actual row choices $S$ of the data $(A,w)$ where $S$ wins weakly, the matrix has full rank, and positive weights sum to less than $t$. The output forgets $S$ and returns the data. Menu errors here measure distance in the **data space**, using the coordinate maximum norm. Inverse operator norm enters through the separate reduction of GTZ to this weighted success test. Changing weights can change the row count in that reduction.

Write $f$ for this output map. When every datum below $t$ admits a strict winner, [ExcessCore](Lean/RA18/ExcessCore.lean) identifies both the robust locus and the stable core with **exactly the strictly successful pairs**. Each component retains one row choice. [ExcessBall](Lean/RA18/ExcessBall.lean) and [ExcessGame](Lean/RA18/ExcessGame.lean) turn the interior misses into a positive distance bound by the finite covering and domination theorems of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336), Chapter 7.

For $1\le j\le 6$, [ExcessIntrinsic](Lean/RA18/ExcessIntrinsic.lean) and [ExcessBoundary](Lean/RA18/ExcessBoundary.lean) give
$$
 W_{\infty,M}(f,K)=W_{\infty,R}(f,K)=0,\qquad
 0<W_{j,M}(f,K)=W_{j,R}(f,K).
$$
The Lean proof invokes `StructureCompetition.theorem1_simultaneous_minimum` and `StructureCompetition.theorem2_errors` directly. For any continuous surjection onto the program space the same positive number lower-bounds both finite-menu errors upstairs, for the respective nonempty component families. For an **open** continuous surjection the robust adaptive error is also zero upstairs. Arbitrary maps that forget the actual chosen rows are outside this statement. The audit traces both book theorems from `six_competition` through the proof terms.

[AI source review of the representation and threshold](review-near.md)

## Why more contacts than labels are necessary

Let $N$ denote the number of labels, independent of the original number of rows. Call an $r$-set blocked if some nonzero input has nonpositive gap. In a prescribed family of blocked sets an active member wins weakly and hence has a zero test. At any **local** minimum of total positive weight keeping the family blocked, with full column rank, one has
$$
 \#\{\text{active members}\}> N
$$
provided total weight is below $r$ and every set of at most $r+1$ labels has weight below one. This includes cost one for $r\ge2$ and $N>r+1$. Rows and weights may both move.

1. [ExcessNear](Lean/RA18/ExcessNear.lean) removes inactive constraints. Among such local systems choose one with fewest active members. A contact test $F_S$ supported on $S$ decomposes as $C_S+B_S$ along and orthogonal to the image of $U=\operatorname{diag}(\sqrt w)A$. Its squared projected norm is $\sum_i w_i F_{Si}^2$. [ExcessTest](Lean/RA18/ExcessTest.lean) shows why the corresponding inequality suffices even when the proposed projected part is only a representative modulo the orthogonal complement.
2. [ExcessDrift](Lean/RA18/ExcessDrift.lean) varies the weights with $U$ fixed. The matrix $M_{Si}=F_{Si}^2$ is injective. Thus at most $N$ active members would make it square and invertible. [ExcessPrices](Lean/RA18/ExcessPrices.lean) rescales the tests so each column of $F$ has squared norm one.
3. For $y=Ba$, vary the orthogonal part to $B+yu^\top$. The compensating motion of $U$ is given in [ExcessMotion](Lean/RA18/ExcessMotion.lean). [ExcessLimit](Lean/RA18/ExcessLimit.lean) solves for new prices with the same inverse of $M$. Increase the weight of one test $J$ by $s$ and take $u=s C_J$. The constant and linear terms cancel in the cost difference. [ExcessQuadratic](Lean/RA18/ExcessQuadratic.lean) bounds $2y_J-\|y\|^2$ by a weighted mean of $(1-w_i)F_{Ji}^2$. Each such value is attained by setting $a=F_{Ji}e_i$. Strict concavity forces all the maximizing vectors $y$ to coincide whenever $F_{Ji}\ne0$.
4. [ExcessJoint](Lean/RA18/ExcessJoint.lean) uses reciprocity to equate sizes of overlapping supports. [ExcessLaw](Lean/RA18/ExcessLaw.lean) shows that labels detected together share one distribution $B_{Si}^2/(1-w_i)$ on contact patterns. The probability of missing coordinate $i$ is exactly $w_i$. As in the common-distribution interpretation of the weighted game in §9.8 of the monograph, a sum of coordinate errors below one forces simultaneous success somewhere. This last step is proved here by a finite sum. [ExcessSupport](Lean/RA18/ExcessSupport.lean) applies it to one support plus one further label. Overlapping supports coincide, and injectivity forces singleton supports. The projection would then have diagonal $w$ and trace strictly less than its rank, a contradiction.
5. [ExcessLocal](Lean/RA18/ExcessLocal.lean) proves the count. [ExcessEscape](Lean/RA18/ExcessEscape.lean) gives the local alternative for any blocked menu of size at most $N$. There are arbitrarily close full-rank systems of lower total weight on which **every** listed choice fails even weak domination.

[AI source review of the local inequality](review-excess.md)

## A rational test for all real rank-three instances

[CubicCounts](Lean/RA18/CubicCounts.lean) gives a strict determinant criterion for **every row count**. Some real rank-three isometry with $n>3$ violates the conjecture if and only if there are $A\in\mathbb Q^{6\times3}$ and $w\in\mathbb Q^6$ satisfying

$$
w_i>0,\qquad \sum_i w_i<1,\qquad
\det\!\left(A^\top\operatorname{diag}(\mathbf1_I-w)A\right)<0
\quad\text{for each of the 20 triples }I.
$$

The six rows of $A$ represent weighted labels. There are no extra constraints on $A$. A passing input to `RA18.Weight.Cubic.check` would yield a counterexample at the explicit row count

$$
D=\prod_i\operatorname{den}(w_i),\qquad
6\le N=\sum_i Dw_i < D .
$$

The proof uses $Dw_i$ copies of label $i$, then whitens the columns. Each row is tested with normalized weight $Dw_i/N\ge w_i$. Invertibility of a selected square block forces three distinct source labels. This is a finite rational check for a **given** input. The quantifier over rational inputs is unbounded. No passing input or universal exclusion is established here.

* [CubicSign](Lean/RA18/CubicSign.lean) combines a positive plane and a negative test by congruence. [CubicOpen](Lean/RA18/CubicOpen.lean) applies the universal plane theorem below to a minimum obstruction. One small increase of all weights preserves a positive plane for each triple while making every losing witness strictly negative. The determinant must then be negative. Conversely, a single negative determinant forces full column rank and negativity on every triple rules out any positive semidefinite slack.
* [CubicRat](Lean/RA18/CubicRat.lean) proves openness in all 24 real variables together and transfers feasibility to rational data. The theorem `original_rank_three` in [CubicCounts](Lean/RA18/CubicCounts.lean) establishes the equivalence with the original inverse norm statement. `through_three` extends the universal test to all cases of rank or corank at most three.
* For related determinant methods in the six-row and seven-row unweighted cases see [Acevedo, Blekherman, Debus, Lee and Riener, §3.3](https://arxiv.org/html/2612.26932v1#S3.Thmtheorem30). The variable weights in the test above are essential when changing row count.

[Independent AI review of the rational reduction](review-cubic.md)

## Arbitrary deletions and the universal plane

Let the weight sum at a minimum obstruction be $t<1$. [SparseUniversal](Lean/RA18/SparseUniversal.lean) gives a positive plane on the exterior of **every** $r$-set $I$, including sets that fail weak domination. At $n=2r$ this also gives a positive plane on every $r$-set itself. [SparseUniversalThree](Lean/RA18/SparseUniversalThree.lean) therefore forces a unique kernel line on every tight triple in the rank-three six-label problem. At least two selected rows detect the line.

For the failed case, split a joint certificate at $I$ into two matrices $b,q$ using [the centered row evaluations](Lean/RA18/SparseUniversalPrices.lean). Their squared energies differ by $r-t$. Without a positive plane, the [hyperplane argument](Lean/RA18/SparseUniversalPlane.lean) and [orthogonal projection](Lean/RA18/SparseUniversalEnergy.lean) put that difference into one fixed direction on the $I$ side. Adding back the row evaluations can only increase the directional energy. The resulting rows each have squared norm one, and each column is supported on at most $r-1$ labels because $I$ itself fails. [Cauchy–Schwarz](Lean/RA18/SparseUniversalCap.lean) bounds the directional energy by $r-1$, contradicting the strict budget.

For an arbitrary nonempty set of $p$ removed labels, [SparseRequired](Lean/RA18/SparseRequired.lean) supplies an exterior subspace of strict gains with dimension $k$ satisfying $k+p>r$. If the dimension from the spectral split satisfies $k+p=r+1$, one common tight selection is effective at every removed label. In particular, deleting one label leaves strict gains in every nonzero direction. A pair that occurs in no common effective contact also leaves strict gains in every nonzero direction. The exterior here can have more than $r$ rows.

[AI review of the universal plane](review-universal.md) · [AI review of the deletion argument](review-required.md)

### Opposing readings at one other contact

[The cancellation result](Lean/RA18/SparseCross.lean) applies at any minimum of total weight below one. For any nonzero $x$ with $g_T(x)\le0$, some tight selection $S$ has a nonzero zero-test $y$ and two distinct labels $i,j\in S\setminus T$ for which
$$
 (a_i^\top x)(a_i^\top y)(a_j^\top x)(a_j^\top y)<0.
$$
If $T$ wins weakly and $g_T(x)=0$, a possibly different contact forces the same sign conflict on two labels of $T\setminus S$. In six-label rank three the two entering labels are effective together on $S$ and the two departing labels are effective together on $T$. [SparseCrossConflict](Lean/RA18/SparseCrossConflict.lean) proves the general selection by comparing a squared sum with a sum of squares using common nonnegative contact prices.

[AI source review of the sign test](review-cross.md)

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

## Testing all weight directions and moving the rows

For each tight set $S$, choose **any** nonzero null vector $z_S$. Form the matrix $L_{Si}=(a_i^\top z_S)^2$. At any minimum of positive rank with independent row outer products, [ContactDrift](Lean/RA18/ContactDrift.lean) and [ContactRead](Lean/RA18/ContactRead.lean) give

$$
\sum_i v_i\le0,\qquad Lv\ge0\quad\Longrightarrow\quad v=0 .
$$

In particular $L$ has full column rank and $L^\top p=\mathbf1$ has a strictly positive solution. The argument uses the spanning theorem at the **perturbed** minimum. Each surviving tight set was tight before, and its chosen null test is still zero. Polarization at both weight vectors forces the covariance perturbation to vanish. The number of tight sets need not be minimal.

[JointDrift](Lean/RA18/JointDrift.lean), [JointRate](Lean/RA18/JointRate.lean) and [JointPrices](Lean/RA18/JointPrices.lean) allow simultaneous first-order changes of rows and weights. They give a possibly different solution $p\ge0$ of the price equations satisfying

$$
\sum_S p_S (\mathbf1_{i\in S}-w_i)(a_i^\top z_S)z_S=0
$$

for every label. Some joint coefficients can be zero. When $N=r(r+1)/2$ and the rows are unit with independent outer products, [JointFrame](Lean/RA18/JointFrame.lean) and [JointLocal](Lean/RA18/JointLocal.lean) imply

$$
\sum_S p_S z_S z_S^\top=I,\qquad
\sum_{S\ni i}p_S z_Sz_S^\top a_i=w_i a_i .
$$

[Independent AI review of the two certificates](review-joint.md)

## Adding a row and choosing its partners

Assume unit rows, independent outer products and $N=r(r+1)/2$ at a positive-rank minimum of total weight below one. For each $(r-1)$-set $T$ let

$$
B_T=\{b\in\mathbb R^r:\ g_T(x)+(b^\top x)^2\ge0\text{ for every }x\}.
$$

Keep only sets allowing strict inequality for all nonzero inputs at some $b$. These $B_T$ are closed, nonempty subsets of the ambient Euclidean space.

* [LinkRow](Lean/RA18/LinkRow.lean) proves that every row $b$ of length greater than one has a strict completion. Expand $bb^\top$ in the outer-product basis. Adding this row at small positive weight and adjusting the existing weights keeps the covariance fixed and lowers total weight. A strict selection must use the new row.
* [LinkTangent](Lean/RA18/LinkTangent.lean) and [LinkLabels](Lean/RA18/LinkLabels.lean) detect the sign of every nonzero tangent at a unit row without a strict completion. The original rows are among these exceptions. [LinkSeparation](Lean/RA18/LinkSeparation.lean) and [LinkFinite](Lean/RA18/LinkFinite.lean) show that the set of exceptional unit vectors is finite. Each incomplete selection contributes one of three symbols, according to weak feasibility and the sign on a chosen negative test. Two distinct exceptions cannot have identical symbols.
* [LinkSphere](Lean/RA18/LinkSphere.lean) identifies weak coverage of the unit sphere by a fixed family with strict coverage outside it. By [LinkCount](Lean/RA18/LinkCount.lean) each original row needs at least $r$ incident members of a covering family. A member can serve at most $N-r$ original labels, by the missing extension theorem.
* [LinkMenu](Lean/RA18/LinkMenu.lean) invokes the finite covering criterion of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The loss is the distance of the new row to the union of the chosen completion regions. Thus $W_\infty=0$ and $W_j>0$ whenever $1\le j$ and $j(N-r)<Nr$. In the six-label rank-three test **no menu of five pairs suffices**. This formal bound leaves the sufficiency of six open.

[TripleTests](Lean/RA18/TripleTests.lean) packages these conditions on **both** sides with the same weights. [SparseIndexSide](Lean/RA18/SparseIndexSide.lean) also requires a strictly positive plane and a negative direction for a losing complementary triple of a winning triple. The theorem `RA18.Weight.three_iff_tested` is an equivalence for failure of the all-row-count weighted rank-three statement. Feasibility of this obstruction is still undecided.

AI source reviews cover [the added row and finite exceptions](review-link.md), [the menu and the combined statement](review-link-menu.md) and [the complement calculation](review-index.md).

## What the unselected rows must do

[ExteriorLine](Lean/RA18/ExteriorLine.lean) gives the all-rank obstruction criterion `RA18.Weight.obstruction_iff_planes`. At **any** minimum weighted obstruction of total weight below one, every weakly winning set $I$ of size $r$ has two vectors $x,y$ satisfying

$$
g_{I^c}(ax+by)>0\quad\text{whenever }(a,b)\ne(0,0).
$$

The plane can depend on $I$. The same plane works for all linear combinations in the display. The argument for this restriction uses no assumption of triangular support, equal rank and corank, unit rows or simple null directions. The complement can contain more than $r$ rows. At rank three on six labels, if both complementary triples win, each has a one-dimensional nullspace. This does not require that such a pair of triples exists.

1. [SparseIndexStart](Lean/RA18/SparseIndexStart.lean) changes coordinates using $I$. Under failure of the plane condition, [SparseIndexMode](Lean/RA18/SparseIndexMode.lean) and [SparseIndexNormal](Lean/RA18/SparseIndexNormal.lean) isolate a single expanding singular direction and fix its signs.
2. [SparseIndexChoice](Lean/RA18/SparseIndexChoice.lean) selects null representatives at multiple exchanges with at most two nonzero coordinates. [SparseIndexPrices](Lean/RA18/SparseIndexPrices.lean) applies the joint certificate to these representatives. [SparseIndexAngles](Lean/RA18/SparseIndexAngles.lean) obtains two families with strictly positive mutual inner products within each family.
3. [SparseIndexSingle](Lean/RA18/SparseIndexSingle.lean) forces a tight one-row exchange for every prescribed outgoing label under the one-mode assumption. [SparseIndexColumn](Lean/RA18/SparseIndexColumn.lean) and [SparseIndexSupports](Lean/RA18/SparseIndexSupports.lean) exclude a negative entry in the exterior coefficient matrix. Its supports overlap and cover the basis coordinates.
4. [SparsePositive](Lean/RA18/SparsePositive.lean) and [SparsePositiveSelection](Lean/RA18/SparsePositiveSelection.lean) treat this last situation directly. If every single exchange failed, [the coordinate leverage bound](Lean/RA18/SparsePositiveLeverage.lean) would imply $r-\sum_i w_i\le r-1$. This contradicts the budget. Thus one exchange wins strictly for every nonzero input, contradicting obstruction. [SparseIndexTwo](Lean/RA18/SparseIndexTwo.lean) concludes that the complement must have a positive plane.

[Independent AI review of the positive-plane argument](review-exterior.md)

## Ranks on the two sides of a contact

[SparseSaturatedRank](Lean/RA18/SparseSaturatedRank.lean) proves a second necessary condition. For every weak winner $I$ in an extremal obstruction at the least failing rank, let $H_I$ be the matrix of its slack. Then

$$
\operatorname{rank} H_I+\operatorname{rank} A_{I^c}>r.
$$

In particular, a rank-one slack requires the exterior rows to span the entire input space. When $r=3$, any weak winner at a subunit minimum either has an effective label or has rank-one slack and full exterior rank. The universal plane argument above excludes the second alternative at six labels.

Here is the argument checked in [SparseSaturated](Lean/RA18/SparseSaturated.lean). Let $U$ be an $m$-dimensional subspace of zero slack, $m>0$. Assume the weighted selection theorem at rank $m$. Write $D$ and $E$ for the weight sums outside and inside $I$, and define
$N(x)=\sum_{i\in I}(1-w_i)a_i(x)^2$,
$F(x)=\sum_{i\notin I}w_i a_i(x)^2$ and
$Q_K(x)=\sum_{i\in K}a_i(x)^2$.
The gap $g=N-F$ is invariant under translation by $U$. On $U$, $F=N$ is positive definite. If the exterior rank were at most $m$, its range on $U$ would be its full range. Apply weighted selection on $U$ to choose $m$ exterior rows $K$ with $F(x)\le DQ_K(x)$ for every $x$. A second selection, on the rescaled inside rows, gives $m$ rows $L$ to remove. Both sets are fixed before testing directions.

For any $x$, [interpolation](Lean/RA18/SparseSaturatedInside.lean) yields $y\in U$ with $F(y)\le E c$ and $N(x+y)\ge Q_L(x)+c$, where $c=\sum_{i\in L}w_i a_i(x)^2/(1-w_i)$. A nonzero direction losing after the exchange would satisfy $0<N(x)\le g(x)+Q_K(x)\le Q_L(x)$, forcing $c>0$. Invariance of the gap and [Young's inequality](Lean/RA18/SparseSaturatedEnergy.lean) would give

$$
Q_K(x)+c\ \le\ F(x+y)\ \le\ F(x)/D+F(y)/(1-D)
\ \le\ Q_K(x)+Ec/(1-D).
$$

This contradicts $D+E<1$. At the least failing rank, the full null space is nonzero and proper, so its dimension qualifies for the two lower-rank selections.

[Independent AI review of the rank argument](review-saturated.md)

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
