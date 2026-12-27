# Power savings for nonnegative rank and extension complexity in fixed dimension

[Minrui Xu](https://orcid.org/0009-0004-9123-7093) · [Preprint v1](https://doi.org/10.5281/zenodo.25680563) · [Source snapshot](https://github.com/nuodeng33/open-math-lean-studies/tree/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC)

A polytope given by $n$ vertices has a lift with $n$ inequalities by taking a simplex. For every fixed ambient dimension $d$ the results here give a **uniform power saving**. There is an explicit $0<\eta_{d+1}\le 1/2$ for which $2n^{1-\eta_{d+1}}$ inequalities suffice. One can also take $n$ to count the relative facets of the input. These bounds concern existence over the reals. The exponent can be extremely small, and the bound can exceed the elementary one at practical input sizes.

The result settles the sublinear question for fixed dimension at least three in [Kwan, Sauermann and Zhao, §13](https://arxiv.org/pdf/2006.08836#page=30). [Shitov, Conjecture 6.3](https://doi.org/10.1070/IM8698) concerns the facet count. The [earlier polygon result](https://doi.org/10.5281/zenodo.25666351) proves square-root order in dimension two. A general square-root upper bound in higher dimension remains outside this result.

## Scope of the comparison

[Comparator](comparator.fixedxc.json) selects 51 theorems. The [Challenge](statement/FixedXCPalomarChallenge.lean) gives the statements and their mathematical vocabulary. The [Solution](proof/FixedXCPalomarSolution.lean) brings in the proofs. The names in the tables are relative to the `FixedXC` namespace. The comparison includes the 45 endpoints of the [published audit](https://github.com/nuodeng33/open-math-lean-studies/blob/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC/Lean/Audit.lean) and six more theorems from the same source on the savings exponent, a lower example and exact coverage. The tables give the scope of the formal claims. The original article contains further intermediate results, computational illustrations and bibliographic discussion.

### Exact factorization and bounded projection

A dictionary of width $m$ is a nonnegative matrix with $m$ columns. An exact factorization $A=UV$ uses a single dictionary $U$ for every column of $A$ and nonnegative coefficients in $V$. The zero matrix permits width zero. Let $B_r(n)=2n^{1-\eta_r}$ with $\eta_r$ the Lean function `gain r`. Rank without a qualifier means ordinary real rank.

A formulation with $m$ inequalities is a **nonempty bounded** solution set of real linear inequalities and affine equations in a finite-dimensional space, with a linear map whose image is exactly the input set. Equations are free. Write $\operatorname{xc}$ for the minimum such $m$ on a polytope. A presentation in the input space restricts to an affine subspace and imposes $n$ inequalities $f_i(x)+b_i\ge0$. Redundancy is allowed. A relative facet is a maximal proper nonempty exposed face. A geometric extension with budget $m$ lists all vertices of a nonempty lifting polytope without repetitions, counts at most $m$ such facets and projects exactly by a linear map.

| Declaration | Statement in this model |
| --- | --- |
| `gain_pos` | $\eta_r$ is positive for every natural rank bound $r$. |
| `gain_le_half` | $\eta_r\le 1/2$ for every $r$. The exponent is the reciprocal of an integer at least two. |
| `power_factorization` | For $n\ge1$ rows, an arbitrary column index type and rank at most $r$, every nonnegative matrix factors with width at most $B_r(n)$. The selected conclusion is the real bound in the paper's fixed-rank theorem. Its integer inequality is an intermediate step. |
| `power_vertices` | The hull of any list of $n\ge1$ points in $\mathbb R^d$ has a formulation with at most $B_{d+1}(n)$ inequalities. Points may repeat and the hull may have lower dimension. |
| `power_facets` | Every nonempty bounded set with a presentation using $n\ge1$ inequalities has a formulation of size at most $B_{d+1}(n)$. |
| `geometric_extension_iff` | For any set $P$ and budget $m$, a geometric extension within that budget exists exactly when $P$ has a formulation with some $k\le m$ inequalities. |
| `facetCosts_eq_geometric` | The costs attained by nonempty bounded presentations with $n$ inequalities equal those of nonempty finite hulls with at most $n$ distinct relative facets. This includes $n=0$. |
| `power_geometric_projection` | For a nonempty finite hull with $N$ distinct relative facets there is a geometric extension with at most $B_{d+1}(N)$ facets. A singleton has $N=0$ and admits zero facets. |
| `power_vertex_projection` | The corresponding geometric bound for a nonempty list of length $t$ is $B_{d+1}(t)$. A list of exactly the vertices is allowed. |
| `sublinear_projection` | Given $d$ and $\varepsilon>0$, one threshold works for all sufficiently large $n$ and all nonempty finite hulls given by a list of length $n$ or having at most $n$ facets. The lifting polytope has strictly fewer than $\varepsilon n$ facets. |

### Uniformity and the size of the remaining gap

Write $V_d(n)$ for the largest extension complexity of an $n$-point list's hull, $F_d(n)$ for the largest cost of a bounded nonempty set presented with $n$ inequalities, and $R_r(n)$ for the largest nonnegative rank of an $n$-row nonnegative matrix of rank at most $r$ with any **finite** number of columns. These are `worst`, `worstFacets` and `worstRank`. We use positive list lengths. In the bounds below $s$ is a natural multiplier and $T(r,s)$ denotes the explicitly defined `threshold r s`.

| Declaration | Statement in this model |
| --- | --- |
| `bounded_extensions` | For $n\ge T(d+1,s)+1$, every $n$-point list in dimension $d$ admits a formulation for its hull with $sm\le n$ for its number $m$ of inequalities. |
| `bounded_extensions_of_inequalities` | For $n\ge T(d+1,s)$ the same $sm\le n$ guarantee holds for every bounded nonempty set presented with $n$ inequalities. |
| `exact_nonnegative_factorizations` | For each $r,s$ and all sufficiently large $n$, any nonnegative matrix with $n$ rows, arbitrary column index type and rank at most $r$ factors with width $m$ satisfying $sm\le n$. |
| `sublinear_extensions` | For fixed $d$, $V_d(n)=o(n)$. |
| `sublinear_facets` | For fixed $d$, $F_d(n)=o(n)$. |
| `sublinear_factorizations` | For fixed $r$, $R_r(n)=o(n)$. |
| `fixed_dimension_power` | For every $d$ one positive exponent at most $1/2$ suffices simultaneously for the power bounds on $V_d(n),F_d(n),R_{d+1}(n)$, for every $n\ge1$. |
| `full_dimensional_lower` | For $d\ge2,\ n\ge d+1$ some full-dimensional hull $P$ has exactly $n$ distinct vertices and $4dn\le(\operatorname{xc}(P)+d+1)^2$. |
| `fixed_dimension_bounds` | For $d\ge2$, $V_d(n)\ge2\sqrt{dn}-d-1$ for $n\ge d+1$, and $V_d(n)=o(n)$. |
| `fixed_dimension_range` | For $d\ge2,\ n\ge d+1$, $2\sqrt{dn}-d-1\le V_d(n)\le B_{d+1}(n)$. |
| `worstRank_lower` | For $d\ge2,\ n\ge d+1$ the rank extremum satisfies $4dn\le(R_{d+1}(n)+d+1)^2$. |

Only the upper bounds apply to every input. The lower results supply examples or inequalities on maxima. The proof gives no efficient algorithm, bound on bit complexity or guarantee of rational factors.

### Spatial lifts and test decompositions

For a list $p$ of $n$ points, write $S(p)$ for the matrix of **all** affine tests nonnegative on the list, each column evaluated on every row. Homogenization prepends a 1 to each point. Weak order means that all increasing maximal row determinants are nonnegative, or all are nonpositive. Zero determinants are allowed. A weak chart takes an ordered sublist, fixes signed rows with four coordinates in weak order, and represents all restricted columns as evaluations of linear forms in these rows. The forms may vary by column. A chart cover may reorder, overlap or repeat rows but has to cover every row.

For rows in $\mathbb R^{d+1}$, insert each row in turn before an increasing tuple of $d$ interior rows and compute the determinant. If all these determinants have one weak sign, the tuple is supporting. The endpoint condition requires at least one of the first and last determinants to vanish for every supporting tuple. An endpoint chart represents all restricted columns by signed four-coordinate rows subject to this condition. Empty charts impose no endpoint test. Put $L(n)=168\sqrt n+5$.

| Declaration | Statement in this model |
| --- | --- |
| `Spatial.cover_bound` | For $n>0$, fix $t$ quotients of the homogeneous row space, each of dimension at most three. Suppose every column of $S(p)$ is a sum of nonnegative evaluations of forms descending to these quotients, one per quotient. Then $tL(n)$ inequalities suffice for the hull. |
| `Spatial.centre_bound` | For $n>0$, suppose the hull has a presentation and each defining inequality is tight throughout some member of a fixed family of $t$ nonempty affine subspaces of codimension at most three. Then $tL(n)$ inequalities suffice. |
| `Spatial.ordered_bound` | For $n\ge4$ in dimension three, if every increasing four-row determinant of the homogeneous list has the same strict sign, the hull has complexity at most $336\sqrt n+10$. |
| `Spatial.moment_bound` | The same bound holds on the three-dimensional moment curve $(t,t^2,t^3)$ for $n\ge4$ strictly increasing real parameters, without a spacing or positivity condition. |
| `Spatial.weak_bound` | In dimension three a nonempty weakly ordered homogeneous list gives complexity at most $336\sqrt{n-1}+10$. |
| `Spatial.weak_odd_bound` | In odd dimension $d$, a weakly ordered homogeneous list of length $n\ge2$ gives complexity at most $4(n-1)^{1-\eta_d}$. |
| `Spatial.split_iff_signs` | If the rows span the entire $(d+1)$-dimensional space, the endpoint condition is equivalent to splitting every valid linear form as a sum of two valid forms, one vanishing at the first row and one at the last. Equality holds as linear forms. Here valid means nonnegative on all rows. |
| `Spatial.charts_extension` | If $n>0$ and $t$ weak charts cover $S(p)$, the hull admits a formulation with at most $337\sqrt{tn}$ inequalities. |
| `Spatial.rectangle_extension` | For a nonempty list and a finite presentation of its hull, suppose the slacks on the list equal a residual of nonnegative width $q$ plus a finite sum of nonnegative pieces. Each piece, optionally transposed, has all its nonzero rows represented in one weak chart of length $a$. The budget is $q$ plus the sum of $\min(a,336\sqrt{\max(a-1,0)}+10)$ over pieces. The equality must hold entry by entry. |
| `Spatial.Prism.exact_two` | A ten-point generating list for the prism over $(i,i^2)$, $0\le i<5$ integral, at heights 0 and 1 has least weak chart count two. |
| `Spatial.Prism.no_split` | For any generating list of that prism, the homogenized rows fail the splitting condition at the first and last rows. |

### Paraboloid grids and moment curves

The grid $G_N$ is the hull of $(x,y,x^2+y^2)$ with both coordinates integral in $[0,N)$. The chart lower bounds concern covers of all the tests just defined. They give no such obstruction for arbitrary lifts or additive decompositions.

| Declaration | Statement in this model |
| --- | --- |
| `Spatial.Grid.grid_upper` | For $N\ge2$ and any bijective enumeration of the grid, $4\lceil\log_2 N\rceil$ inequalities suffice. |
| `Spatial.Grid.separation_full` | If $N=2^k$ and $k\ge2$, $G_N$ has affine dimension three, $4^k$ vertices and $2k\le\operatorname{xc}(G_N)\le4k$, with a geometric lift of budget $4k$. It has a vertex enumeration admitting $N$ weak charts for which any cover by $t$ endpoint charts satisfies $N\le12t$. The case $N=2$ is planar. |
| `Spatial.Grid.root_cost` | For any surjective list of samples of the grid and an endpoint-chart cover with lengths $a_i$, $N^2\le\sqrt{12N}\sum_i\sqrt{a_i}$. Repetitions and unequal chart sizes are allowed. |

In the next three statements fix a dimension $d$ and $Q>1$, and use $n\ge2$ positive parameters on the curve $(t,t^2,\ldots,t^d)$. The upper budget is $C(d,Q)\sqrt n\log n$ with a positive constant independent of the sample.

| Declaration | Statement in this model |
| --- | --- |
| `Direct.moment_adjacent` | If successive parameters satisfy $Qt_i\le t_{i+1}$, this budget suffices for a formulation of the hull. |
| `Direct.moment_geometric` | If $Qt_i\le t_j$ for every $i<j$, the budget also suffices for a geometric extension. |
| `Direct.moment_range` | For $d\ge2$ and each $n\ge2$ there exists a sample with strict gaps $Qt_i<t_j$ for $i<j$, complexity at least $2\sqrt n-3$ and the stated upper bound. The theorem gives no lower bound for a prescribed progression. |

### Dictionary menus

For a nonempty compact target $K$ in the unit cube, fix a nonempty menu of at most $j$ dictionaries of width $w$ before seeing the target point. Their columns lie in the cube. Each point can choose one dictionary and coefficients in $[0,2]^w$. Write $W_j$ for the least worst-case error in the coordinate supremum norm. The positive budget $j$ admits repetitions. The fully adaptive error $W_\infty$ permits a new dictionary for every point, and $\Gamma=W_1-W_\infty$. At width zero the only output is zero. At positive width the fully adaptive error on a cube target is zero.

For finite matrix targets in this section $n$ counts **columns**. Feasibility at $(r,n,w,j)$ means that for every matrix with any positive finite row count, $n$ columns, entries in $[0,1]$ and rank at most $r$, the column set has $W_j=0$. The dictionaries may depend on the matrix. Throughout the next table $n,j\ge1$.

| Declaration | Statement in this model |
| --- | --- |
| `power_menu` | If $n\le jk$, some feasible width is at most $B_r(k)$. |
| `sublinear_menu` | For fixed $r,s$ and every sufficiently large $k$, a single width $w$ with $sw\le k$ is feasible for all $n,j$ satisfying $n\le jk$. |
| `long_coverage` | For fixed $r$ and $s\ge1$, every sufficiently large width $w$ is feasible for all $n\le jsw$. |
| `menu_bounds` | For $d\ge2,\ n\ge d+1$ and rank cap $d+1$, $n\le jk$ and $w\ge R_{d+1}(k)$ suffice. Every feasible width for these parameters obeys $4dn\le j(w+d+1)^2$. |
| `generic_menu_lower` | For each $d\ge2,\ n\ge d+1$ there is a cube matrix with $n(d+1)$ rows, $n$ columns and rank at most $d+1$ for which the same necessary inequality holds simultaneously for all widths and budgets attaining zero error. |
| `generic_menu_obstruction` | One matrix of the same size and rank cap works simultaneously for all $w\ge1$ and $j$ with $j(w+d+1)^2<4dn$. Its adaptive error is zero and $W_j>0$. Some $\delta>0$ depending on the budgets gives $W_j\ge W_\infty+\delta$ and $\Gamma\ge\delta$ under entrywise perturbations of size at most $\delta$. |
| `adjacent_gap` | For $d\ge2$ and every $w,j\ge1$, there is a first positive column count where budget $j$ fails for rank cap $d+1$ but $j+1$ suffices. One cube matrix at that count has $W_j>W_{j+1}=W_\infty=0$. At all matrices within some entrywise radius $\delta>0$, both $W_j-W_{j+1}$ and $\Gamma$ are at least $\delta$. |

The perturbation statements concern error gaps. Perturbed matrices need not retain the rank or cube hypotheses or exact coverage. The strict gap can already occur at rank cap three.

### Exact coverage and approximation

Here $K\subseteq[0,1]^n$ is nonempty, compact and convex unless otherwise indicated. Write $s$ for the dimension of its **linear span**, $n_*=\max(n,1)$ and $J(n,w)=n_*^{\max(w-1,0)}$. Using linear dimension matters for a target in an affine plane missing the origin.

| Declaration | Statement in this model |
| --- | --- |
| `Library.threshold` | Some positive finite budget gives zero error exactly when $w\ge s$. Then $J(n,w)$ suffices. Width zero therefore works exactly for the singleton at zero. |
| `Library.only_in_the_limit` | For $1\le w<s$, every positive finite budget has positive error, while $W_\infty=0$ and $W_j\to0$ as $j\to\infty$. |
| `Library.smallest_witness` | For $1\le w<s$ and $j\ge1$, the least cardinality of a nonempty finite subset of $K$ with positive $W_j$ is $jw+1$. Here compactness of $K$ can be dropped. |
| `Library.profile` | For any cube matrix $A$ with $n$ rows and at least one column, replacing its columns by their convex hull preserves $W_1$ at every width. The hull has finite exact threshold $\operatorname{rank}A$ with sufficient budget $J(n,w)$ there and above. At positive widths below rank the positive finite errors converge to the zero adaptive error, and the least witness size is $jw+1$. Witness points may lie outside the original sample. |
| `Library.long_at_threshold` | For any $w\ge3,\ j\ge1$ some finite cube sample in a possibly larger ambient dimension has a hull of span dimension $w$. At width $w$ its error is positive for budget $j$, zero at $J(n,w)$ and zero with adaptive choice. The example depends on both $w$ and $j$. |
| `Library.sharp_decay` | For $1\le w<s$ put $h=s-w$. There is $c(K,w)>0$ with $c(K,w)\le jW_j^h\le n_*^{s-1}(h+1)(3(h+1))^h$ for all $j\ge1$. Thus the error has order $j^{-1/h}$. |

## Provenance and checks

All 15 principal declarations listed in the table of §17 of the paper are among these 51 theorems. The planar agreement lemma `plane_iff` and the general separated-row argument `Direct.fixed_gap` are supporting proofs in the published sources. Of the latter family the comparison selects the three named moment-curve results.

The fixed-rank argument constructs a common nonnegative dictionary. The spatial applications use the earlier rank-three construction. The field-of-definition lower bound is related to [Padrol, Corollary 18](https://doi.org/10.1137/16M1063721). The grid upper bound adapts the interval reflection of [Bogomolov, Fiorini, Maksimenko and Pashkovich, Lemma 1](https://doi.org/10.1007/s00454-015-9682-1). The menu setting and finite approximation theorem come from chapter 7 of [Xu and Wang](https://doi.org/10.5281/zenodo.25578336). The rate above is specific to nonnegative dictionaries with bounded coefficients. [Metadata](formalization.yaml) identifies the mathematical sources and the earlier formalizations separately. No historical priority claim is made.

The [v1 record](https://github.com/nuodeng33/open-math-lean-studies/blob/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC/Verification/verify.log) concerns 125 FixedXC, 39 PolygonXC and two StructureCompetition modules using Lean 4.37.1. It records trust-zero checking, a fresh kernel replay and 301 dependency checks. This record pertains to the published development. The comparison here allows only `propext`, `Classical.choice` and `Quot.sound`. The independent Challenge has one intentional proof placeholder per target statement. The reported zero count of unfinished proofs in the metadata refers to the Solution.

Minrui Xu is the responsible author and maintainer. OpenAI models assisted in deriving proofs, finding examples, writing Lean, checking the mathematics, preparing the manuscript and adapting the project for Palomar. The [source reviews](https://github.com/nuodeng33/open-math-lean-studies/blob/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC/Verification/paper-review.md) were AI-assisted. The comparison makes no claim of external human peer review or endorsement by other authors.

The FixedXC release uses [CC BY 4.0](LICENSE). Reused material retains its applicable terms, including the Apache-2.0 notices from the Formal Conjectures Authors, the earlier PolygonXC code and the two included StructureCompetition modules. External dependencies retain their own licenses.

## Reproducing the comparison

Use Lean 4.37.1 with the checked-in manifest. The independent statement uses only Mathlib and the standard library. Four elementary numeral proofs are written out to preserve their module-specific names after combining declarations into a single Challenge file. They supply the usual instance that two is at least two. No reviewed theorem is used as an assumption. All 166 imported local proof modules match the published ZIP byte for byte. [Source map](SOURCE-MAP.tsv) lists the original paths and SHA-256 digests. The reference archive has SHA-256 `4b29c7b534915388ccb987d7daee0f6c4017d7827acb6a04c6668b0b0b875d58`.

For a local build, run `lake exe cache get` followed by `lake build FixedXCPalomarSolution FixedXCPalomarChallenge`. The Challenge contains intentional proof placeholders and may warn about generated numeral names. For the protected comparison use the [pinned full workflow](.github/workflows/palomar-preflight.yml) with `comparator.fixedxc.json`. That workflow runs on creation of the designated release branch.

[License and attribution](LICENSE-SCOPE.md) documents the original sources and the changes for this comparison.
