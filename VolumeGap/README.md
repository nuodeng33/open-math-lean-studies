# TR-03 · A uniform strict gap over positive spectra

**Partial result.** The joint order requested in [TR-03](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/TR-03/README.md) remains open in this development. The lower bound proved in this directory stays bounded as the dimensions increase.

For $2\le k\le n-2$ the formalized lower bound is

$$
R_{n,k}\ \ge\ \frac{3(k+1)}{2(k+2)}\ >1 .
$$

For example, the right side is $9/8$ at $k=2$, $5/4$ at $k=4$, and approaches $3/2$ as $k$ increases. This is a bound on the supremum. A strictly positive spectrum with $x_k<y_k$ exists for each admissible pair. No attainment of the supremum over spectra is assumed.

## Scope and proof map

* [Model](Lean/TR03/Model.lean) and [Schur](Lean/TR03/Schur.lean) retain the full real orthogonal group. The adversary chooses one orientation before the selector chooses a $k$-set. The minimum and maximum at each positive spectrum are attained. The residual trace is exactly the inverse trace on the complementary principal block of the precision.
* [Spectrum](Lean/TR03/Spectrum.lean), [Minors](Lean/TR03/Minors.lean), [Volume](Lean/TR03/Volume.lean) and [Tail](Lean/TR03/Tail.lean) justify the symmetric-polynomial identity, the volume average, the equality criterion and boundedness of the supremum. Equality $x_k=y_k$ requires a common orientation making every selection have the same error.
* [Moments](Lean/TR03/Moments.lean) and [Projection](Lean/TR03/Projection.lean) use the real planar identity $(a^2+b^2)^2=(a^2-b^2)^2+(2ab)^2$. For an orthonormal pair of columns $a,b$ of length $N$, the fourth powers of the oriented areas obey
  $3\sum_i(a_i^2+b_i^2)^2\le 2N\sum_{i,j}(a_i b_j-a_j b_i)^4$.
* Put $s=n-k$ and let $L_j(P)$ be the sum of squares of all principal minors of order $j$ of a real orthogonal projection $P$ of trace $s$. [Contract](Lean/TR03/Contract.lean), [Border](Lean/TR03/Border.lean) and [Layers](Lean/TR03/Layers.lean) condition on $s-2$ coordinates and count the ordered extensions to prove $3L_{s-1}(P)\le2(k+2)sL_s(P)$. A singular pivot has only singular principal extensions.
* [Weighted](Lean/TR03/Weighted.lean) identifies $L_{s-1}$ with a polynomial expression for the determinant-squared weighted inverse trace. [Comparison](Lean/TR03/Comparison.lean) and [Spike](Lean/TR03/Spike.lean) then give $3x_k\le 2(k+2)s$ for every positive precision spectrum dominating an $s$-coordinate mask. The comparison only uses inverses on nonsingular blocks.
* [Lower](Lean/TR03/Lower.lean) takes precision eigenvalues $1+t$ on the mask and $t$ off the mask, for $t>0$. A scalar polynomial inequality extends to zero. It involves no exchange of a limit with the maximum or minimum. See `TR03.ratio_lower` and `TR03.strict_spectrum`.

## How much does a missing selection cost?

In the space of residual vectors with the sup metric, distance to the hyperplane at coordinate $I$ equals that selection's nonnegative loss. [Competition](Lean/TR03/Competition.lean) identifies the optimal error $W_j$ of a menu of at most $j$ selections with the actual minimax residual for that menu size. In particular $W_{\binom nk}=x_k$.

[Private](Lean/TR03/Private.lean) combines this representation with the same spectra used above. Fix any $1<c<3(k+1)/(2(k+2))$ and $A>0$. There is **one positive spectrum** on which

$$
c\,W_{\binom nk}<y_k,\qquad
A\,y_k<W_j\quad(1\le j<\tbinom nk).
$$

For each omitted set the adversary can permute the large covariance eigenvalues onto those coordinates. This costs at least $1/t$ for any remaining selection, while the volume average stays bounded. The adversary sees the menu, then chooses one orientation, then the selector picks the best available member. This second comparison concerns restricted menus. It gives no growing lower bound for the original unrestricted ratio.

`TR03.simultaneous_gap` uses finite-menu attainment and the neighborhood cover theorem from the [Lean companion](../StructureCompetition/Lean) of Minrui Xu and Zemao Wang's [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336). The numerical bound `TR03.ratio_lower` has a separate proof. [Audit.lean](Lean/Audit.lean) checks the proof dependencies of both.

## Verification and attribution

From `VolumeGap/Lean` with the pinned Lean 4.37.1 toolchain, run

```sh
lake exe cache get
python verify.py --fresh
```

Alternatively, supply an existing clean cache of the pinned packages with `--packages PATH`. The verifier uses an empty output directory, `--trust=0`, warning-as-error, an axiom audit, proof dependency checks and kernel replay. The extra `--fresh` step replays the root with all imports from an empty kernel environment. [Machine log](verification.txt) · [Independent AI review of the lower bound](review.md).

For prior all-spectrum upper bounds see [Holden's TR-03 note](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/references/holden-further-2026-09-14/TR-03/manuscript.tex). The lower-bound proof does not assume those estimates.

Research lead · Minrui Xu. OpenAI Codex assisted in the mathematics, Lean proofs, writing and automated review. No external human peer review or historical priority is claimed.
