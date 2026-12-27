# AI-assisted mathematical audit of the fixed-rank power bound

**Finding.** I found no mathematical gap in the fixed-rank power bound or in the passage between inequality budgets and distinct relative facets in the frozen snapshot `proof03`. A single positive saving $\eta_{d+1}$ works for rank at most $d+1$, point lists in dimension $d$ and facet counts in that dimension. The saving is extremely small.

**Review history.** I first reconstructed the power argument directly from a predecessor's Lean sources without consulting the other audit or the proof note. This revision retains that reconstruction and the two counterexamples to possible shortcuts. For `proof03` I read the integer linear hash, checked its interface to the recursive partitions and cost calculation, reviewed the seven modules establishing the geometric facet correspondence, and reran the companion exact-arithmetic script. These checks cover the power argument and the facet correspondence. The snapshot contains additional results outside this review.

This is a source-level mathematical assessment. I did not compile or replay the frozen project, run its axiom audit, verify priority, or compare the wording and numbering of the original papers. The supplied problem references were the fixed-dimensional worst-case question of Kwan, Sauermann and Zhao, §13, and Shitov's 2019 Conjecture 6.3. The mathematical consequences below specify the scope of the assessment.

## Exact statement and scope

For every natural rank bound $r$ there is a number $0\lt \eta_r\le 1/2$ determined solely by $r$. For every $n\ge1$, every column index type $J$ in the stated Lean universe, and every entrywise nonnegative real $n\times J$ matrix $A$ of ordinary rank at most $r$, there exist a natural number $m$ and entrywise nonnegative matrices $U,V$ with

$$
A=UV,\qquad U\in\mathbb R^{n\times m},\quad V\in\mathbb R^{m\times J},
\qquad m\le 2 n^{1-\eta_r}.
$$

The finite-dimensional column span lies in $\mathbb R^n$ even when $J$ is infinite. The order of quantifiers in `Width` fixes $U$ across the entire family of columns. The proof of `Power.factor` chooses each corresponding coefficient vector to form $V$. In particular, for finite matrices transposition also gives the bound in terms of the shorter side. This follows immediately from the matrix statement.

With $r=d+1$, the bound holds for the convex hull of any list of $n\ge1$ points in $\mathbb R^d$, including lower-dimensional hulls and repeated points. It also holds for every nonempty bounded set presented by an affine subspace and $n$ inequalities. The three maxima in `fixed_dimension_power` range over such point lists, inequality presentations and nonnegative matrices with any finite number of columns.

The frozen snapshot also handles **geometric counts at both ends**. Write $\phi(P)$ for the number of distinct nonempty maximal proper exposed faces of a nonempty finite hull $P$. In `power_geometric_projection`, the extension is a finite nonempty polytope $Q$ in some Euclidean dimension, with a linear map $\pi$ such that

$$
\pi(Q)=P,\qquad \phi(Q)\le 2 \phi(P)^{1-\eta_{d+1}}.
$$

The input generators need not be distinct or extreme. The conclusion supplies a list of distinct vertices exhausting the extreme points of $Q$. The companion theorem `power_vertex_projection` uses the input list length in place of $\phi(P)$ on the right. Listing every vertex once gives the corresponding vertex-count result. Section 7 below distinguishes these geometric statements from `power_facets`, which takes an inequality presentation.

At each fixed dimension the power bound implies a worst-case $o(n)$ bound and precludes $n^{1-o(1)}$ growth. The displayed bound leaves a gap above square-root order. It gives neither an $O_d(\sqrt n)$ upper bound in all dimensions nor a lower example whose ratio to $\sqrt n$ diverges. No power saving uniform over unbounded dimension, efficient algorithm, bit bound, or rational factorization is asserted.

Source locations include `Power.lean` lines 19–67, `PowerBounds.lean` lines 27–89, `RankReduction.lean` lines 21–42, `Growth.lean` lines 36–85, `Facets.lean` lines 43–65 and `PolygonXC/Basic.lean` (definition of `Width`).

## Reconstruction and attempted falsification

### 1. Selecting buckets of size proportional to the input

Write each test column as $P c$, with $P$ having $r$ signed coordinates. The target of the split is $t$ children of an arbitrary prescribed positive size $b$, using $F b$ input rows for a fixed $F=F(r,t)$. The proof needs a threshold linear in $b$.

* The finite Ramsey selection records all projected ranks $s\le r$, all choices of $s$ columns, determinant signs and the comparison bits on $s+2$ rows. Appending trailing rows permits recovery of the shorter tuples. Choosing a column basis **after** this homogeneous selection yields rank $s$ and one nonzero ordered maximal minor. Sign homogeneity then makes every ordered maximal minor nonzero with the same sign. Rank drops, including $s=0$, are allowed.
* The determinant coordinates put a variable row in slot $p$ with fixed earlier left anchors and later right anchors. Evaluation at the left anchors is triangular with nonzero diagonal. Multiplying by the signed determinant of the left frame gives positive coordinates on the middle rows and fixes the orientation without an extra continuous choice.
* For adjacent slots, write $D_{uv}$ for a consistently oriented determinant with two free rows. On five ordered positions $a,b,c,d,e$, the comparisons $D_{ab}D_{cd}\le D_{ad}D_{bc}$ and $D_{bc}D_{de}\le D_{be}D_{cd}$ have the same truth value. If both comparisons were false, multiplication and cancellation of the positive $D_{bc}D_{cd}$ would give $D_{ad}D_{be}\lt D_{ab}D_{de}$. Plücker's identity makes the left side $D_{ab}D_{de}+D_{ae}D_{bd}$. Hence $2D_{ab}D_{cd}\le D_{ac}D_{bd}$, giving ratio growth by a factor of two. The spare right anchor permits the second comparison with the same fixed determinant rows. Adjacent coordinate comparisons imply all ordered comparisons by positivity.
* The sample size $N$ is fixed before $b$. Start with $N$ disjoint input buckets of size $M=(N C_{\mathrm{chart}}+1)b$, where $C_{\mathrm{chart}}$ counts the finite charts. A chart records row positions, reduced rank and projected coordinate indices. It does not store real-valued entries. For one coordinate and one line in the product of buckets, fewer than $C_{\mathrm{chart}}b$ elements can lie in color classes of size below $b$. A union bound over the $N$ coordinates therefore gives a base transversal with at least $b$ same-color replacements in every position.
* The color guarantee holds for **one replacement at a time**. For instance, color a $9\times9$ grid according to whether both indices are nonzero. Every single-coordinate replacement at the origin preserves its color, while changing both to nonzero indices changes it. The proof uses only middle replacements, so the original left and right anchor rows stay fixed. If the projected coefficients for the original test and a replacement differed, evaluating on the unchanged original left anchor rows would contradict invertibility of the projected left frame. Hence one coefficient vector works for every replacement. For a pair of retained positions far apart, compare each replaced row to the same unchanged intervening row in a separate transversal. This proves the needed inequality for any pair of chosen representatives. Spacing by $K^2+2$ suffices using the weaker linear growth estimate in `Rapid.distant`, where $K=2(r+1)^2$.

The input multiplier is $F=N(NC_{\mathrm{chart}}+1)$ with $N=\text{pooledBound}(r,\ell)+1$, $\ell=3(2^{r^2}t)(r^2+1)(K^2+2)$, and $C_{\mathrm{chart}}$ the cardinality of `Chart r ℓ N`. All of these are independent of $b$. The embeddings distinguish row **indices** even when row values coincide.

The relevant chain is `RamseyBound`, `Palette`, `ThinRank`, `Window`, `Plucker`, `AnchorRatio`, `Anchor`, `BucketStar`, `BucketChart` lines 104–129, `BucketRows` lines 60–101, `Buckets` lines 35–95 and `GuardedSplit` lines 15–38.

### 2. Why ordinary separation would fail

Group consecutive slots in triples consisting of a left guard, an interior bucket and a right guard. Hold the guard representatives fixed. For coordinates $p\lt q$, let $L_i,T_i(x),R_i$ be the $q/p$ ratios at those three positions. Write $Q=K^2$. Rapidity gives $L_i\le T_i(x)\le R_i$ and $Q R_i\le L_j$ for $i\lt j$. Sharing between arbitrary representatives requires positive scales satisfying

$$
K\frac{T_j(y)}{L_j}\alpha_i(x)\le\alpha_j(y)
\le\frac{T_j(y)}{K R_i}\alpha_i(x).
$$

**Counterexample to dropping the buffer.** Take three bands with indices $i=0,1,2$, $L_i=Q^{4i}$, $R_i=Q^{4i+3}$ and two interior ratios $Q^{4i+1},Q^{4i+2}$. Rows $(1,T)$ realize the data and every transversal is rapid. Adjacent gaps attain equality, so the two inequalities coincide for each adjacent pair. The first pair forces $\alpha_1$ proportional to the varying $T_1$. The second forces $\alpha_1$ constant. This contradicts positivity.

The source avoids this obstruction. In each block of $r^2+1$ bands, mark one maximizer of $R_i/L_i$ per coordinate pair and choose an unmarked band. Among $2^{r^2}t$ blocks, $t$ chosen bands share all left/right comparison directions. For any two retained bands, the marked index lying between them has span at least the span of the appropriate endpoint. Thus for each fixed coordinate pair one of the following inequalities holds uniformly over retained pairs.

$$
Q R_i^2/L_i\le L_j\quad\text{or}\quad Q R_i\le L_j^2/R_j.
$$

Set $v_0=1$, $v_j=K(R_j/L_j)v_{j-1}$. The first alternative permits $\alpha_i(x)=v_iT_i(x)/R_i$, the second permits $\alpha_i(x)=v_i$. Substitution gives the inequalities for adjacent pairs, and the staircase monotonicities extend them to all pairs. The choice may depend on the coordinate pair and is fixed before the test.

See `GuardBuckets.lean` lines 32–77, `BufferedBands.lean` lines 32–134, `Scale.lean` lines 15–70 and `UniversalScale.lean` lines 15–73.

### 3. Signed coefficients, zeroes and exact corrections

At a node of local rank $s>0$ let $A_i(x)$ denote its positive rows and $U_i,V_i$ its guards. All children use the **same** signed vector $c$ for the current test. At each guard maximize the coordinate value times $|c_j|$. Rapidity forces the maximizing indices to be nondecreasing for any nonzero test, including ties. For $c=0$ choose a constant maximizing index. Hence at most $s\le r$ bands change index between guards.

For guard maxima $p,q$ at $u,v$, put

$$
E_j=(u_p/u_q)\min(u_q/u_j,v_q/v_j).
$$

Then $|c_j|\le E_j |c_p|$. In a steady band with $p=q=h$, put $e_h=0$ and $e_j=E_j$ elsewhere. Each interior row $A$ satisfies $A\cdot e\le A_h/4$, since $Q\ge4s$. As at least one interior row exists, nonnegativity of the test there implies $c_h\ge0$. No division by a test coefficient is needed. For any deduction $d_j\le |c_j|/2$ the exact identity

$$
A\cdot(c-d)=(A_h/2-2A\cdot e)c_h+
\sum_j A_j\big(c_j-d_j+2e_jc_h-\mathbf 1_{j=h}c_h/2\big)
$$

has nonnegative generators and coefficients. This works even when the deducted coordinate differs from the recipient's own maximizing index.

For a changing source $a$, use $w_i(x)=\alpha_i(x)A_i(x)_p$. On earlier recipients take $u=U_a,v=V_a$ and index $p$. On later recipients swap $u,v$ and $p,q$ in the envelope and use index $q$. Denote the resulting first index by $j_0$. For any representative $y$ and $0\le\rho(x)\le w_i(x)/w_a(y)$, write $Z(x)=\rho(x)A_a(y)$. The scale inequalities and the guard bounds imply $K Z_l E_l\le A_i(x)_{j_0}$ for every coordinate $l$. With $\beta=s/K\le1/2$, the extra correction is

$$
\beta |c_{j_0}|A_{j_0}-Z\cdot c
=(\beta A_{j_0}-Z\cdot E)|c_{j_0}|+
\sum_l Z_l(E_l|c_{j_0}|-c_l).
$$

All components are nonnegative. Deducting $\beta |c_{j_0}|$ from the indicated coordinate in the steady identity and adding this correction represents $A\cdot c-Z\cdot c$. Outside the chosen region the construction sets the multiplier in $Z$ to zero, so the generators stay nonnegative on their full domain. No sign or nonnegativity assumption on a test evaluated at the guards was used.

See `Envelope`, `Stable`, `Masks.changes`, `WideLabel`, `Signal.correction`, `Steady` and `Receiver` lines 23–55.

### 4. The recursive invariant that prevents hidden width costs

An abstract layout fixes a row set $X$, a terminal tag in $[k]$ for each row, and a region for each signature. The layout precedes the data. For each data set, every signature receives a tile with positive weights $v$ and an auxiliary nonnegative dictionary of width $b$, **before** a test is supplied. For each admissible test a selection partitions the rows into the exact regions of the used signatures. On each used region $R$ a tile expresses the value as

$$
f(x)=v(x)y_{\operatorname{tag}(x)}+g(x),
$$

where $y\ge0$ and $g$ has one nonnegative representation on all of $R$. In `Plan`, `serves` is quantified for each selected row, but its witness works on the entire associated region. Taking one witness per used signature is therefore valid.

For a fixed child signature the same $R$ and tag map apply in every child, even if their actual partitions for this test disagree. For every child $i$ define

$$
\lambda_{i,l}=\max_{x\in R,\ \operatorname{tag}(x)=l}v_i(x)/w_i(x),
\qquad \widehat v_i(x)=v_i(x)/\lambda_{i,\operatorname{tag}(x)} .
$$

Empty fibers get scale one. Pick a maximizing representative $z_a(l)$ in each nonempty source fiber. These choices depend only on the tile and guards. For source $a$, the new shared coefficient is $\lambda_{a,l}y_l$. The source retains its original remainder. On recipient $i$ and row $x$ of tag $l$, let $z=z_a(l)$ and $\rho=\widehat v_i(x)/w_a(z)$. Then

$$
f_i(x)-\widehat v_i(x)\lambda_{a,l}y_l
=\big(f_i(x)-\rho f_a(z)\big)+\rho g_a(z).
$$

The first part uses §3 and the second uses the source auxiliary dictionary pulled back by the fixed representative map and rescaled by $\rho$. Thus arbitrary variation of $g_a$ within a tag is harmless. Using an arbitrary representative instead of a maximum could make $\widehat v_i>w_i$ and violate the cap.

**A concrete failure of that shortcut.** Let $r=2,K=18,Q=K^2$. Use guard ratios $[1,Q^3]$ and $[Q^7,Q^{10}]$, and rows $(1,T)$ at the two consecutive interior powers in each interval. The first scale alternative gives wide weights $(Q^{-2},Q^{-1})$ and $(KQ,KQ^2)$. Give the first child weights $(1,Q^5)$, the second its wide weights, all with one tag. Take $f(T)=Q^8+T$ and source coefficient $\min_y f_1(y)/w_1(y)=(1+Q)Q^6/K$. An identity auxiliary dictionary can represent the leftover. If the first recipient row determined its scale, its second row would receive the primary value $Q^3(1+Q)Q^6/K>Q^8+Q^2$, forcing negative residual. The maximum used by `Peak` prevents this.

For each test, a single hash is chosen for the whole node and is injective on all its changing children. In each color there is either a unique transmitter or none. Its selected child partition is copied across that color, so every other child of that color only needs the steady calculation. Empty or idle colors may borrow any child partition and use zero primary coefficients. The next region is exactly the corresponding hash color times the child region. Distinct active signatures used for one test have disjoint regions, even though unused alternatives may overlap them. Masking each tile by its fixed region, then concatenating all tiles, gives one dictionary of width $|S|(k+b)$. In particular, no enumeration of all possible partitions is charged or needed.

See `Layout` lines 20–74, `Region` lines 67–111, `Peak` lines 25–77, `Receiver` lines 57–84, `Routing` lines 47–82, `Choice` lines 19–82, `Branch` lines 23–96 and `Recursion` lines 25–64.

### 5. Linear hashing, full cost and interpolation

For $r>0$ define the number of slopes $h$, the side length $a$, the child count $t$ and the color budget $z$ by

$$
h=r^2+1,\qquad a=8h^2r^2,\qquad t=a^2,\qquad z=ha .
$$

Identify the children with the integer square $\{0,\ldots,a-1\}^2$. Slope $i\in\{0,\ldots,h-1\}$ assigns the color $H_i(x,y)=x+iy$. This is ordinary integer arithmetic. The maximum is at most $h(a-1)\lt z$, so all codes fit. Two distinct keys can collide at most once. If their codes agree at $i\lt j$, subtracting the equalities gives $(j-i)y=(j-i)y'$, so $y=y'$ and then $x=x'$.

The required quantifier is **one slope simultaneously separating the entire set of changing children for this test at this node**. For a set of size at most $r$, reserve a possible collision slope for every ordered pair. A dummy slope is harmless for a diagonal pair or one with no collision. At most $r^2$ indices have been reserved, so at least one slope remains. That slope separates all distinct keys in the set. It may change with the test. The whole hash family is included in the fixed layout, and each slope/color pair has a predetermined region. Some colors can be empty, as happens for slope zero. The idle branch may borrow a partition from any child, so an empty color causes no difficulty.

The per-level signature multiplier, counting every slope, every color slot and every ordered pair of coordinate indices, is

$$
B=h z r^2=h^2 a r^2=\frac{a^2}{8}=\frac{t}{8}.
$$

For example, $r=3$ gives $h=10$, $a=7200$, $z=72000$, $t=51{,}840{,}000$ and $B=6{,}480{,}000$. Counting all the colors, including unused ones, still meets the required bound.

Thus `lineArity` is $64(r^2+1)^4r^4$, a polynomial of degree twelve. This observation concerns the branching factor alone. The input threshold $F$ still contains a finite Ramsey bound. In `Saving.lean`, `multiplier` uses `lineArity` and `geometric` supplies `hash_linear` to `uniform_power`. The separate construction for already rapid inputs is outside this argument.

A steady table has $s(s+1)$ generators. A receiving table adds $s+1$ correction generators and $b$ auxiliary generators. The active case pays for all $t$ transmitters and all $t$ recipients, namely $t^2((s+1)^2+b)$. The idle case costs $t s(s+1)$. Both fit in $C b$ where $C=(t+1)^2((r+1)^2+1)$ and $b\ge1$. The $k$ primary generators are shared within each signature. No factor of $k$ appears in the receiver cost.

The depth-$l$ tree has $t^l k$ rows, $B^l$ signatures, auxiliary width $C^l$ and input threshold $F^l k$. At each step the subtrees use the original signed rows of ambient rank bound $r$, while the common reduced coordinates are local to the parent calculation. Thus a rank drop does not alter any layout dimensions. If the local rank is zero, every tested value on the selected rows is zero and the branch uses empty tiles. At the root, the global case $r=0$ has width zero directly.

Choose $k=C^l$. For $l\ge1$, a selected piece of $t^l k$ rows has width $2B^l k$, and

$$
(2\cdot2^l)(2B^l k)\le t^l k
$$

by $4\cdot2^l\le 8^l$. Each further piece comes from the actual complementary row set, which still admits the same rank model. Identity width on fewer than $N=(FC)^l$ leftover rows gives total width $m$ satisfying $2\cdot2^l m\le n+2\cdot2^l N$. Hence $2^l m\le n$ once $n\ge D^l$ for $D=4FC$, since $4^l\ge 2\cdot2^l$. At $l=0$ use the identity.

Finally set $e=\max(2,\lceil\log_2 D\rceil)$, $\eta_r=1/e$, $l=\lfloor\log_{2^e} n\rfloor$. Then $D^l\le n\lt (2^e)^{l+1}$, giving $n m^e\le(2n)^e$ and the claimed real bound, including $n=1$. Lean uses a natural ceiling logarithm also at rank zero. Strict positivity of the gain follows from the finite positive denominator. For every $n\le 2^e$, the real upper bound is at least the trivial width $n$.

See `LinearHash` lines 18–87, `Routing` lines 24–45, `Recursion` lines 47–64, `Saving` lines 20–80, `Peeling` lines 64–108, and `Exponent` lines 19–71.

### 6. Extensions and the other displayed consequences

* **Vertices.** Use all valid affine tests, each with $d+1$ signed coordinates. For each used generator take a witnessing column and a complementary test summing to a constant. Summing their coefficient vectors gives a rescaling positive on every used generator and makes the lifted row sums constant. Zero out unused coordinates. Intersect the affine span of the lifted rows with the nonnegative orthant. This is bounded by the constant sum. Each projected coordinate is the difference of two valid tests, yielding a linear projection. A strict separator of any purported extraneous image point would contradict the lifted nonnegative representation on the affine span.
* **Inequalities.** Index the columns by every point of the presented set. Normalize each nonzero generator by its column sum, assigning zero to unused generators. In the affine span of the graph of the coefficient map, every supplied slack equals its linear readout. The sum of nonnegative extra coordinates equals the continuous total slack at the projected point, bounded on the bounded base. This controls the lift even when the coefficient assignment is discontinuous. Both constructions have finitely many free affine equations and exactly $m$ nonnegativity inequalities, and the image equality holds in both directions.
* **Extrema.** The matrix and hull infima have witnesses of width at most $n$, and the presented case has a direct witness of size $n$. The nonempty bounded sets of attainable natural costs have maxima. This rules out an accidental default value for an empty or unbounded extremum.
* **Lower end.** For $d\ge2,n\ge d+1$, `fixed_dimension_range` uses a separate lower argument. A small generic perturbation of moment-curve vertices preserves strict exposure and a full affine frame. A homogeneous subspace on $m+d+1$ coordinates needs at most $(m+d+1)^2/4$ nonpivot entries. A scalar retraction to their generated field preserves that subspace and yields a displacement zero on tight slacks. Two-sided feasibility and extremality force the projected displacement to vanish. Thus all $dn$ independent coordinates belong to the field, giving $2\sqrt{dn}-d-1$. This lower bound concerns the worst case.
* **Menus.** `power_menu` concerns matrices in $[0,1]$ with $n$ **columns**, any positive finite row count, $j\ge1$ dictionaries and $n\le jk$. Split the columns into $j$ padded blocks of size $k$, transpose, apply the rank bound, then normalize. The resulting common width bound is $2k^{1-\eta_r}$ per dictionary. The actual dictionaries can depend on the input matrix. Compactness of the output space identifies zero error with exact representability.

Sources include `Balance`, `Slice`, `Lift`, `SlackBalance`, `SlackLift`, `BoundedGraph`, `Growth`, `Facets`, `DimensionBounds`, `Generic`, `VertexField`, `MenuUpper` and the imported PolygonXC modules `LowerProjection`, `LowerField` and `Strategies`.

### 7. Distinct facets, input descriptions and output budgets

**Meaning of a facet.** `IsFacet P F` asks for a nonempty proper exposed face $F$ that is maximal under inclusion among proper exposed faces. `facetCount` counts distinct sets with this property. The ambient space may have larger dimension than the affine hull. The convention gives a singleton zero facets.

Here is an independent check against the usual relative codimension-one convention in positive dimension. The reviewed Lean argument works directly with maximal proper exposed faces. In $S=\operatorname{aff}(P)$ let $f\ge0$ expose $F$ by equality. If $\operatorname{aff}(F)$ has codimension at least two in $S$, choose an affine form $g$ on $S$ vanishing on that span and linearly independent of $f$ as affine forms on $S$. After changing sign, some generator has $g>0$. At all such generators $f>0$. Subtracting the least positive ratio $f/g$ times $g$ leaves a valid test with a larger contact set. It cannot vanish on all of $P$ by independence. Such tests on $S$ extend to the ambient finite-dimensional space. Thus maximality forces codimension one. Conversely, a proper exposed face containing a codimension-one exposed face must have the same supporting hyperplane within $S$ and hence the same contact set.

**From input facets to inequalities.** For $P=\operatorname{conv}\{p_i\}$ and a valid affine test $f$, write $Z(f)=\{i:f(p_i)=0\}$. If $g$ is also valid, positive somewhere on $P$, and $Z(f)\subseteq Z(g)$, the number

$$
\lambda=\min_{i\,\mid\,g(p_i)>0}\frac{f(p_i)}{g(p_i)}
$$

exists and is positive. The test $f-\lambda g$ is valid on every generator and hence on the hull. This proves that inclusion of zero traces implies inclusion of contact sets. Two facets with the same trace coincide. The facet set is therefore finite before its `ncard` is used for enumeration. Duplicate or nonextreme generators do not impair the argument.

Take any $y\in S\setminus P$. Strict separation gives a valid $f$ with $f(y)\lt 0$. Choose such an $f$ with inclusion-maximal $Z(f)$ among the finitely many possible traces. The condition $y\in S$ prevents $f$ from vanishing on all of $P$. For every valid $g$ positive somewhere with $Z(f)\subseteq Z(g)$, one must have $g(y)\lt 0$. Otherwise $f-\lambda g$ would still separate $y$ and would acquire at least one additional zero on a generator. Taking $g=1$ excludes an empty contact set. Taking a supporting $g$ for a proper exposed face containing the contact of $f$ forces the same trace by maximality, hence the same face. The contact of $f$ is a facet.

Crucially, **every** supporting test with that same contact separates this $y$. This permits fixing one test for each facet before testing any outside point. Intersecting the chosen half-spaces with $S$ therefore recovers exactly $P$. The proof works for a supplied complete list with repetitions, or for a duplicate-free enumeration from the count.

**From inequalities back to input facets.** A bounded nonempty presentation with $n$ rows is compact and convex. If every row tight at a feasible point $x$ is also tight at another feasible point $y$, both $x\pm\delta(x-y)$ remain feasible for sufficiently small positive $\delta$. The affine equations are preserved, and only finitely many positive slacks need protection. Thus an extreme point is determined by its tight rows. There are finitely many extreme points. Compact convex generation by extreme points, with the closure removed using finiteness, gives a finite hull.

For each facet $F$ choose $x\in F$ maximizing by inclusion the set of strictly positive row slacks. If a row tight at $x$ were positive somewhere else on $F$, a midpoint would enlarge that set. Every row tight at $x$ is consequently tight on all of $F$. Choose $y\in P\setminus F$. At least one such row is positive at $y$, since otherwise the feasible step $x+\delta(x-y)$ would violate the supporting inequality of $F$. The row contact is a proper exposed face containing $F$ and must equal $F$. Every facet occurs as a row contact, so $\phi(P)\le n$. Redundant rows may define smaller contacts, the whole set, empty contacts, or repeated facets.

**Degeneracy check.** Consider the unit square in the plane $z=1$ inside $\mathbb R^3$. Besides its four side inequalities one may repeat $x\ge0$ and add $x+y\ge0$, $z-1\ge0$ and $1\ge0$. On the square, these extra rows respectively repeat a side, touch a single vertex, vanish everywhere and vanish nowhere. The count of distinct relative facets is still four. The side inequalities alone leave $z$ free in ambient space, which explains why the affine hull remains in the presentation. This example is a mathematical check of the definitions.

It follows that `facetCosts_eq_geometric` identifies the **sets of attainable costs** for $n$ input inequalities and for nonempty finite hulls with **at most** $n$ distinct facets. Padding uses zero rows. The $n=0$ case of `power_geometric_facets` uses a direct zero-inequality formulation. It does not invoke the positive-row matrix estimate with zero rows.

**Output counts.** `geometric_extension_iff` states the following equivalence at every budget $m$.

$$
\operatorname{HasGeometricExtension}(P,m)
\quad\Longleftrightarrow\quad
\exists k\le m,\ \operatorname{HasExtendedFormulation}(P,k).
$$

A nonempty bounded lift with $k$ inequalities is transported linearly to finite Euclidean coordinates, where it is a finite hull with at most $k$ geometric facets. The projection is transported along the same equivalence. Conversely, the facet presentation of a geometric lift gives a formulation with its actual number of facets and finitely many free equations. Composing projections preserves the exact image. In particular, the extension need not use all available facets, and no equality between the number of supplied rows and the actual facet count is assumed.

The seven modules checked for this correspondence were `FacetTests` lines 21–131, `FacetSeparation` lines 19–100, `FacetList` lines 19–92, `FinitePresentation` lines 41–114, `FacetCount` lines 17–84, `GeometricLift` lines 21–88 and `GeometricFacets` lines 18–109.

## Independent exact-arithmetic checks

In the initial review I exercised the correction and transmission formulas using integer and reduced rational arithmetic in memory. I later reconstructed the checks in `power-example.py` using Python’s standard library. I reran that script during this review. The local arithmetic check does not establish the Ramsey, recursive or asymptotic statements. It covers the two buffer alternatives, changes in both directions of transmission, repeated tags, zero source entries, signed coefficients, steady representations and tests with more than one changing child.

Use $s=3,\ K=32,\ Q=K^2$ and rows $(1,x,x^2)$. The guard exponents for $x=Q^u$ were

| Alternative | Left exponents | Right exponents |
|---|---|---|
| First | 0, 11, 24, 39 | 5, 17, 31, 47 |
| Second | 0, 16, 30, 42 | 8, 23, 36, 47 |

Each band used interior exponents $L+1,L+2,R-2,R-1$, here with $L,R$ denoting integer exponents. Zero-based row $y$ in band $i$ had tag $y\bmod2$ and child weight $1+((7(i+1)+11y)\bmod17)$. The source coefficient per tag was half the minimum of test value divided by child weight on that tag. The residual was kept explicitly. For the sorted 16 interior abscissas, the 206 tests per alternative consisted of zero, the three coordinate monomials, all $(x+a)(x+b)$ with $a\le b$, all $(x-a)(x-b)$ with equal or consecutive roots, all $x+a$ and $x(x+a)$, and $x-a_{\min}, a_{\max}-x, (x-a_{\min})(a_{\max}-x)$.

For each alternative, 100 tests had at least two changing children. Among 302 transmitter choices, 118 had transition $0\to1$, 68 had $0\to2$, and 116 had $1\to2$. I checked every transmitter selected by those tests against itself and all steady children. Both alternatives together passed 3,456 coordinate cap checks, 9,824 steady representations, and 8,064 row reconstructions, including 100 zero-valued source entries. All primary contributions and residuals were nonnegative, and every pair summed exactly to the target value.

The script also reproduces the two counterexamples in sections 2 and 4. It separately tests integer linear hashing on the $5\times5$ subgrid by enumerating all subsets of size at most $r$ for $1\le r\le5$, including the empty subset at each rank. The counts were 26, 326, 2,626, 15,276 and 68,406, totaling **86,660**. At the actual side length $a$ it checks code ranges at selected boundary keys, one pair colliding at each designated slope, and a translated $r$-point configuration for which the first $r-1$ slopes all fail together. The exact budget equality $8B=t$ was checked in each case. These are finite tests. The script does not enumerate the full squares or test arbitrary polytopes.

## Snapshot identification

The reviewed Lean snapshot is `proof03`, with toolchain declaration `leanprover/lean4:v4.37.1`. The FixedXC source import closure rooted at `GeometricFacets` has **75 modules**, including the **68** in the closure rooted at `Power`. Their SHA-256 manifest digests are as follows.

| Root | SHA-256 |
|---|---|
| `GeometricFacets` | `a99e661d54880573369f1afd6480d9e93deae4f8ca87cd15940d3eac0d3577bf` |
| `Power` | `460748037cc935a261ad7409a91acf2f002fa16ea29c5f7fa7e931e35f125fa6` |

For either root, follow imports within `FixedXC` only and include the root itself. For each module in ascending ordinal order by bare module name, concatenate the lowercase SHA-256 of the raw file bytes, two spaces, the bare filename including `.lean`, and LF. Hash this UTF-8 manifest without a BOM. The digests identify the reviewed source closures, excluding other namespaces, compiled objects, build logs and tests. They do not imply use of every imported declaration. A separate textual scan of the frozen FixedXC and PolygonXC library modules found no standalone occurrences of `sorry`, `admit`, `axiom` or `native_decide`. Such a scan cannot establish kernel verification.
