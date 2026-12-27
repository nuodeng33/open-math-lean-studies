# TR-03 · A joint upper bound and strict sampling gaps

**Partial result.** The joint order requested in [TR-03](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/TR-03/README.md) remains open in this development. Write $r=\min(k,n-k)$. This branch proves a square-root upper bound and a strict lower bound. It reduces the two-variable growth problem in both directions to a single balanced sequence. The growth rate of this sequence remains undetermined.

For $2\le k\le n-2$, put $m=n-k$ and choose any integer $1\le d\le m$. The formalized bound is

$$
\frac{3d(k+1)}{(k+d)(d+2)}\ \le\ R_{n,k}\ \le\ \frac{260}{3}\,2^{22}\sqrt{\min(k,n-k)} .
$$

Taking $d=2$ gives $3(k+1)/(2(k+2))>1$. Whenever $d^2\le k$ the bound is at least $3-9/d$. In particular $\liminf_{\min(k,n-k)\to\infty} R_{n,k}\ge3$. This leaves both convergence and unbounded growth undecided. A strictly positive spectrum with $x_k<y_k$ exists for each admissible pair. No attainment of the supremum over spectra is assumed.

## A square-root upper bound without an external hypothesis

[HardUpper](Lean/TR03/HardUpper.lean) proves `TR03.Hard.joint` and `TR03.Hard.spectrum` for every $1\le k\le n-2$. The second result holds before the supremum over spectra. For $n=2k$, the factor $260/3$ can be omitted. The proof first establishes a balanced case bound and then applies [the two reductions](Lean/TR03/Universal.lean). Here is a map of the balanced argument.

* **Spectral input.** We use the harmonic test, volume-sampling counts and clipping idea of [Sidney Holden, September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/references/holden-further-2026-09-14/TR-03/manuscript.tex). [ClipEqual](Lean/TR03/ClipEqual.lean) equalizes the diagonal of a precision block using plane rotations. [ClipHarmonic](Lean/TR03/ClipHarmonic.lean) bounds $k(|S|-k)$ by $x_k\sum_{i\in S}1/\lambda_i$. [Clip](Lean/TR03/Clip.lean) combines this with the counting argument. For $k\ge64$, set $d=\lfloor\sqrt{k}\rfloor+1$, $t=e_{k+1}/e_k$, $a=dt$ and $b=t/(2^{20}d)$. If $x_k<kb$, it produces $j$ head coordinates of weight at least $a$, $3k/4\le j\le k$, and an integer $p$ with $k-j\le p\le k/2$ and $p^2\ge k$. On the remaining coordinates $D=\operatorname{diag}(\min(1,\lambda_i/b))$ has trace at least $2^{18}p$.
* **One open event.** Split a $2k$ by $k$ standard Gaussian matrix into the head $Y$ and remaining rows $Z$. [HardPrices](Lean/TR03/HardPrices.lean) shows that a selection of error below $kb$ with this column span implies one common real matrix $B$ with $\|I-YB\|_F^2<1/4$ and $\operatorname{tr}(B^\top Z^\top D Z B)<k$. This event is open by a union over all $B$.
* **Row deletion.** Write $\delta=p^2/k$ and $R=(YY^\top+\delta I)^{-1}$. If $\operatorname{tr} R<k/(4096p)$, [HardWindow](Lean/TR03/HardWindow.lean) finds $p$ rows $W$ whose removal leaves a matrix $U$ with $P=I-U^\top(UU^\top+\delta I)^{-1}U$ of trace at most $3p$, yet $\operatorname{tr}(WPW^\top)\ge256p^2$. For each fixed set of removed rows, condition on $U$. [HardDelete](Lean/TR03/HardDelete.lean) gives a union bound of $2^j\exp(-32p^2)$.
* **Free coefficients.** On the other event, condition on $Y$. The fit inequality forces full row rank. Mix two independent copies of $Z$ on the row space of $Y$ and its orthogonal complement. After fixing the latter copy, [HardClip](Lean/TR03/HardClip.lean) eliminates every possible contribution of the free columns at a loss in trace of at most $k-j$. [HardConditional](Lean/TR03/HardConditional.lean) tests the first copy against two positive contractions. The mean of the quadratic form is at least $32p^2$, while any successful fit forces its value below $4p^2$. The conditional probability is at most $\exp(-4p^2)$. Both tail estimates use the [Gaussian law and its proved invariances](Lean/TR03/Gauss.lean).
* **One common orientation.** [HardProbability](Lean/TR03/HardProbability.lean) gives a bound of $\exp(-3k)$ for each coordinate set. [HardHaar](Lean/TR03/HardHaar.lean) transfers the bound to a normalized Haar rotation by integrating in two orders. The choice of basis for a fixed full-rank Gaussian matrix needs no measurable selector. [HardCommon](Lean/TR03/HardCommon.lean) takes the union over at most $4^k$ sets, obtaining one orientation with every error at least $kb$. This contradicts the spectral input. The bound $y_k\le 2^{22}\sqrt{k}\,kb$ finishes the large balanced case. Smaller $k$ use $R_{n,k}\le k+1$.

The audit follows `Hard.joint` through the spectral, Gaussian, rotation and dimension-transfer theorems. The monograph dependency reported below belongs to the menu results. This upper bound uses the matrix and probability arguments above.

## Scope and proof map

* [Model](Lean/TR03/Model.lean) and [Schur](Lean/TR03/Schur.lean) retain the full real orthogonal group. The adversary chooses one orientation before the selector chooses a $k$-set. The minimum and maximum at each positive spectrum are attained. The residual trace is exactly the inverse trace on the complementary principal block of the precision.
* [Spectrum](Lean/TR03/Spectrum.lean), [Minors](Lean/TR03/Minors.lean), [Volume](Lean/TR03/Volume.lean) and [Tail](Lean/TR03/Tail.lean) justify the symmetric-polynomial identity, the volume average, the equality criterion and boundedness of the supremum. Equality $x_k=y_k$ requires a common orientation making every selection have the same error.
* [Moments](Lean/TR03/Moments.lean) and [Projection](Lean/TR03/Projection.lean) use the real planar identity $(a^2+b^2)^2=(a^2-b^2)^2+(2ab)^2$. For an orthonormal pair of columns $a,b$ of length $N$, the fourth powers of the oriented areas obey
  $3\sum_i(a_i^2+b_i^2)^2\le 2N\sum_{i,j}(a_i b_j-a_j b_i)^4$.
* Put $s=n-k$ and let $L_j(P)$ be the sum of squares of all principal minors of order $j$ of a real orthogonal projection $P$ of trace $s$. [Contract](Lean/TR03/Contract.lean), [Border](Lean/TR03/Border.lean) and [Layers](Lean/TR03/Layers.lean) condition on $s-2$ coordinates and count the ordered extensions to prove $3L_{s-1}(P)\le2(k+2)sL_s(P)$. A singular pivot has only singular principal extensions.
* [Weighted](Lean/TR03/Weighted.lean) identifies $L_{s-1}$ with a polynomial expression for the determinant-squared weighted inverse trace. [Comparison](Lean/TR03/Comparison.lean) and [Spike](Lean/TR03/Spike.lean) then give $3x_k\le 2(k+2)s$ for every positive precision spectrum dominating an $s$-coordinate mask. The comparison only uses inverses on nonsingular blocks.
* [Lower](Lean/TR03/Lower.lean) takes precision eigenvalues $1+t$ on the mask and $t$ off the mask, for $t>0$. A scalar polynomial inequality extends to zero. It involves no exchange of a limit with the maximum or minimum. See `TR03.ratio_lower` and `TR03.strict_spectrum`.

## Varying the contraction rank

For a rank-$d$ real orthogonal projection $P$ on $N$ coordinates, write $p_I=\det P_{II}$, $L_j=\sum_{|I|=j}p_I^2$ and $F=L_d$. Set

$$
T(P,v)=\sum_{|S|=d-1}\left(\sum_{i\notin S}v_i p_{S\cup\{i\}}\right)^2.
$$

[Packing](Lean/TR03/Packing.lean) gives $3T(P,v)\le(d+2)F\|v\|^2$ by induction from the rank-one Cauchy inequality. Here are the main steps.

1. At a putative violation, [CofMaximum](Lean/TR03/CofMaximum.lean) maximizes $t=T/F$ jointly on the compact set of projections and the vector unit ball. The denominator is positive and homogeneity forces a unit maximizing vector.
2. Let $A_i$ and $N_i$ be the parts of $F$ and $T$ indexed by sets containing $i$. Scale coordinate $i$ of the projected space by $\sqrt s$ for $s>0$. Up to a common positive factor, maximal minors containing $i$ acquire a factor $s$. Simultaneously replace $v_i$ by $v_i/s$. The two-sided maximality inequality yields $N_i=t(A_i-Fv_i^2)$ in [CofStationary](Lean/TR03/CofStationary.lean), without any simplicity assumption.
3. [QuadraticSpan](Lean/TR03/QuadraticSpan.lean) supplies a projection $Q$ of trace at most $d(d+1)/2$ fixing coordinatewise products from the range of $P$. Each cofactor column belongs to this subspace by rank-one contraction or vanishes. It contains the maximizer $v$. Subtracting $zQ e_i$ from $v$ preserves $N_i$. The induction applied after contracting $i$ gives
   $3t(A_i-Fv_i^2)\le(d+1)A_i(1-2zv_i+z^2 Q_{ii})$.
4. [CofStep](Lean/TR03/CofStep.lean) and [CofSum](Lean/TR03/CofSum.lean) optimize a scalar inequality, handling $A_i=0$ separately. Summing with $\sum_i A_i=dF$ and the trace bound on $Q$ rules out $3t>d+2$.
5. Testing on the vector of ones gives $3L_{d-1}\le N(d+2)L_d$. For projections of rank $m$ on $k+m$ coordinates, [LayerCarry](Lean/TR03/LayerCarry.lean) iterates contraction with the codimension fixed. The result is $3d L_{m-1}\le m(k+d)(d+2)L_m$. [RankTransfer](Lean/TR03/RankTransfer.lean) converts this to a ratio bound on the original positive-spectrum supremum by the scalar perturbation argument above. The resulting [RankBound](Lean/TR03/RankBound.lean) contains `TR03.rank_bound` and `TR03.approaches_three`.

## Exchange of arbitrary size

Let $P$ be a real projection of rank $m\ge 1$ on $m+k$ coordinates, $k\ge1$. Define $p_B=\det(P_{BB})$, $L_j=\sum_{|S|=j}p_S^2$ and the ordered sum

$$
A_h=\frac{(h!)^2}{(mk)^h L_m}
\sum_{\substack{|B|=|C|=m\\|B\cap C|=m-h}}p_Bp_C .
$$

For $1\le d$ and $h+d\le m+1$, [AllLayers](Lean/TR03/AllLayers.lean) proves

$$
A_h\le\frac{2}{(h+1)(h+2)}
\left(\frac{k+d+\max(h-1,0)}{k}\frac{d+2}{d}\right)^h .
$$

Here $h$ can be zero. For fixed $h$ choose $d$ growing with $d/k\to 0$ within the allowed range. As both $k,m$ tend to infinity, the first three positive orders have upper limits at most $1/3,1/6,1/10$, respectively. These are bounds on averages. They do not identify a single basis optimal at all orders.

* [Quadrature](Lean/TR03/Quadrature.lean) uses all sign vectors and the coordinate axes in a finite positive fourth-moment formula. [Direction](Lean/TR03/Direction.lean) removes the projection onto a single direction and sums the resulting squared minors. Singular minors and a zero projected direction are treated explicitly.
* [OffTop](Lean/TR03/OffTop.lean) and [OffCarry](Lean/TR03/OffCarry.lean) deduce $(j+1)(j+3)d L_{m-j-1}\le(m-j)(k+d+j)(d+2)L_{m-j}$ for $0\le j\le m-d$.
* [Overlap](Lean/TR03/Overlap.lean) proves $p_S=\sum_{B\supseteq S,\ |B|=m}p_B$ for $|S|\le m$. Squaring and summing counts each pair of extensions with multiplicity $\binom{|B\cap C|}{|S|}$. Nonnegativity gives the desired shell bound. The theorem `TR03.Angle.all_swaps` telescopes the adjacent estimates.

## Reduction at fixed complementary size

For $m=n-k$ and $k\ge m\ge1$, [Balanced.lean](Lean/TR03/Balanced.lean) proves

$$
R_{n,k}\le 40 R_{2m,m}.
$$

The stronger per-spectrum statement `TR03.spectrum_to_balanced` produces a positive comparison spectrum in dimension $2m$. The following steps explain where the dimension-free constant comes from.

1. Sort the precision eigenvalues and choose the largest power of two $s$ with $2ms\le n$. Put the first $2ms$ entries in $s$ successive rows of length $2m$, in decreasing order. Let $a$ be the total of the last column. Each column has mass at least $a$. Its mass below the first row is at most $a$, by comparison with the last column one row earlier. Each leftover has size at most $a/s$. See [Arrangement](Lean/TR03/Arrangement.lean).
2. Add $a$ to each top entry to create the smaller precision spectrum. It is bounded coordinatewise by twice the column sums. [Symmetric](Lean/TR03/Symmetric.lean), [Merging](Lean/TR03/Merging.lean) and [Packed](Lean/TR03/Packed.lean) prove that merging positive entries cannot raise $e_m/e_{m-1}$. Consequently the original $y$ is at most $8s$ times the smaller $y$.
3. Choose an optimal orientation for this shifted spectrum. [Flat](Lean/TR03/Flat.lean), [Lift](Lean/TR03/Lift.lean), [Rotation](Lean/TR03/Rotation.lean) and [Exact](Lean/TR03/Exact.lean) use a real orthogonal system on each group of size $s$. The full matrix has exactly the input spectrum. The shift is only used for choosing and comparing the smaller orientation.
4. For any $m$-set retain one representative from each touched group. Losing $h$ representatives costs at most $h/a$ in the shifted core by [Deletion](Lean/TR03/Deletion.lean). Each repeated or leftover coordinate costs at least $1/(4a)$ in the inverse trace of the selected precision scaled by $s$. [Repeated](Lean/TR03/Repeated.lean), [Groups](Lean/TR03/Groups.lean) and [Transfer](Lean/TR03/Transfer.lean) give $5x_{\rm full}\ge s x_{\rm core}$. The factor $40$ follows.

**Earlier conditional comparison.** Applying [Holden, Theorem 1.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/references/holden-further-2026-09-14/TR-03/manuscript.tex) with $C_H=2^{34}e^{2560}$ gives $R_{n,k}\le 40 C_H\sqrt{\min(k,n-k)}$ for $2\le k\le n-2$. Lean proves the implication `TR03.sqrt_transfer` with the external estimate as a displayed hypothesis. The unconditional reduction `TR03.precision_reduction` and the positive-spectrum lower bound use no such hypothesis. The new unconditional upper bound uses a separate proof of the balanced estimate.

## Reduction at fixed selection size

For $2\le k\le n/2$, [Covariance.lean](Lean/TR03/Covariance.lean) proves $R_{n,k}\le(260/3)R_{2k,k}$. Combining both directions, [Universal.lean](Lean/TR03/Universal.lean) gives the following **unconditional** comparison for every $2\le k\le n-2$, with $r=\min(k,n-k)$.

$$
\frac{3(k+1)}{2(k+2)} \le R_{n,k}\le\frac{260}{3}R_{2r,r}.
$$

The supremum over all size pairs with smaller dimension $r$ lies between $R_{2r,r}$ and $(260/3)R_{2r,r}$. The lower inequality for that supremum uses the balanced pair itself. A separate argument below yields a comparison for every single pair.

* [Shift](Lean/TR03/Shift.lean) compares the two elementary ratios after absorbing the tail into the first $2k$ entries. [Walsh](Lean/TR03/Walsh.lean) controls the common shift using real sign matrices. The volume upper expression for the original spectrum is at most $65/2$ times that for the shifted core.
* [Signal](Lean/TR03/Signal.lean), [Pair](Lean/TR03/Pair.lean) and [Observation](Lean/TR03/Observation.lean) split off the signal while preserving all original eigenvalues. One or two readings of a group retain a lower bound on noise along the constant direction.
* [PredictionBridge](Lean/TR03/PredictionBridge.lean) removes at most one direction per group visited three or more times. With $\ell$ touched groups there are at most $(k-\ell)/2$ such directions. [Extension](Lean/TR03/Extension.lean), [Sequential](Lean/TR03/Sequential.lean) and [Remainder](Lean/TR03/Remainder.lean) turn the remaining $k-\ell$ observations into legal distinct choices on the same balanced matrix. This gives $x_{\rm core}\le (8/3)x_{\rm full}$, including a zero shift and a partially filled last block.

Only the family of balanced estimates $R_{2r,r}\le C\sqrt r$ is needed as input in `TR03.balanced_transfer`. The resulting constant is larger than the one in `TR03.sqrt_transfer` above, which uses a wider family of assumptions. Neither implication is an unconditional formalization of the input.

## Reverse transfers for individual dimensions

[Pointwise](Lean/TR03/Pointwise.lean) establishes the following comparison for **each** $2\le k\le n-2$, with $r=\min(k,n-k)$.

$$
\frac{1}{672}R_{2r,r}\le R_{n,k}\le\frac{260}{3}R_{2r,r}.
$$

The two directions hold at the level of positive spectra with the same constants. Given the input spectrum in either problem, the proof supplies a positive comparison spectrum in the other. The new spectrum is chosen before the adversarial rotation. The transfers need not be inverses.

**Keeping the number of observations fixed.** For $k=r$, [DualReverse](Lean/TR03/DualReverse.lean) proves $R_{2r,r}\le193R_{n,r}$. For a prescribed balanced spectrum it provides a positive extension at every factor $c>193$.

* Zero-pad the spectrum provisionally. Write its data matrix as $U\Lambda^{1/2}$ with $U$ an $n$ by $2r$ isometry. At the diagonal orientation of the balanced model some $r$ coordinates leave tail trace at most the balanced worst error $X$. Denote the corresponding $r$ columns of $U$ by $U_1$.
* The [dual set spectral sparsification argument of Boutsidis, Drineas and Magdon-Ismail, Lemma 10](https://www.cs.rpi.edu/~magdon/ps/conference/MatrixReconstructionFOCS2011.pdf#page=5) motivates [DualStep](Lean/TR03/DualStep.lean) and [DualSelect](Lean/TR03/DualSelect.lean). A full proof with two inverse-trace barriers produces one weighted sampler $S$ of $2r$ rows. The same sampler gives $(SU_1)^\top SU_1\succeq I/12$ and $(SU)^\top SU\preceq4I$.
* [DualLoss](Lean/TR03/DualLoss.lean) bounds the sampled fit and sampled tail by $4X$ each. Their difference costs at most $16X$ in squared Frobenius norm. A left inverse of $SU_1$ costs at most $12$ in squared operator norm. Orthogonality adds the original tail cost, giving $193X$. [DualReading](Lean/TR03/DualReading.lean) extends the actual observed labels to exactly $r$ distinct choices, even when samples repeat.
* [DualClosure](Lean/TR03/DualClosure.lean) uses closed inequalities on the rotation and all predictors. Compactness of the orthogonal group makes their projection closed. Thus arbitrarily small positive shifts permit the stated factor. No inverse at a singular block is needed. The constant $193$ follows after taking suprema.

**Keeping the complementary size fixed.** For $n-k=r$, [ReversePrecision](Lean/TR03/ReversePrecision.lean) proves $R_{2r,r}\le672R_{n,k}$. Retain the largest $\lfloor3r/2\rfloor$ precision entries and add a common positive floor to all $n$ entries. [ReverseRows](Lean/TR03/ReverseRows.lean) extracts $2r$ coordinates by deleting rows and columns of a complementary projection with an inverse-trace barrier. [ReverseBlock](Lean/TR03/ReverseBlock.lean) compares the corresponding principal precision block to a rotated balanced spectrum, using the floor for discarded directions. [ReverseX](Lean/TR03/ReverseX.lean) gives $x_{\rm full}\le(28n/r)X$, and [ReverseY](Lean/TR03/ReverseY.lean) gives $nY\le24r\,y_{\rm full}$ for the balanced volume error $Y$. The product of the two constants is $672$.

## How much does a missing selection cost?

In the space of residual vectors with the sup metric, distance to the hyperplane at coordinate $I$ equals that selection's nonnegative loss. [Competition](Lean/TR03/Competition.lean) identifies the optimal error $W_j$ of a menu of at most $j$ selections with the actual minimax residual for that menu size. In particular $W_{\binom nk}=x_k$.

[SimultaneousRank](Lean/TR03/SimultaneousRank.lean) extends the two-dimensional estimate of [Private](Lean/TR03/Private.lean) to all contraction ranks. Choose $1\le d\le n-k$. Fix any $1<c<3d(k+1)/((k+d)(d+2))$ and $A>0$. There is **one positive spectrum** on which

$$
c\,W_{\binom nk}<y_k,\qquad
A\,y_k<W_j\quad(1\le j<\tbinom nk).
$$

For each omitted set the adversary can permute the large covariance eigenvalues onto those coordinates. This costs at least $1/t$ for any remaining selection, while the volume average stays bounded. The adversary sees the menu, then chooses one orientation, then the selector picks the best available member. This second comparison concerns restricted menus. It gives no growing lower bound for the original unrestricted ratio.

`TR03.simultaneous_rank` and `TR03.simultaneous_gap` use finite-menu attainment and the neighborhood cover theorem from the [Lean companion](../StructureCompetition/Lean) of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The numerical bounds `TR03.rank_bound` and `TR03.ratio_lower` have separate proofs. [Audit.lean](Lean/Audit.lean) checks the proof dependencies of both comparisons.

## Verification and attribution

From `VolumeGap/Lean` with the pinned Lean 4.37.1 toolchain, run

```sh
lake exe cache get
python verify.py --fresh
```

Alternatively, supply an existing clean cache of the pinned packages with `--packages PATH`. The verifier uses an empty output directory, `--trust=0`, warning-as-error, an axiom audit, proof dependency checks and kernel replay. The extra `--fresh` step replays the root with all imports from an empty kernel environment. [Machine log](verification.txt) · [AI review of the lower bound](review.md) · [AI review of precision reduction](review-balanced.md) · [AI review of covariance reduction](review-covariance.md) · [AI review of the all-rank estimate](review-cofactor.md) · [AI review of the reverse precision argument](review-reverse-precision.md) · [AI review of the reverse covariance argument](review-reverse-covariance.md) · [AI review of the fourth-moment argument](review-off-top.md) · [AI review of the overlap and menu estimates](review-overlap.md) · [AI review of the general exchange bound](review-all-layers.md) · [AI review of the joint upper bound](review-hard.md).

Research lead · Minrui Xu. OpenAI Codex assisted in the mathematics, Lean proofs, writing and automated review. No external human peer review or historical priority is claimed.
