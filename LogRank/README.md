# Log-rank research in Lean

**The general log-rank conjecture remains open in this project.** This branch contains checked reductions and partial results. It contains no paper and makes no claim to have proved the missing uniform bound.

[Minrui Xu](https://orcid.org/0009-0004-9123-7093). The investigation, code and tests were developed with substantial AI assistance in Codex, including separate AI reviews. Such reviews are not independent human peer review.

## Scope

[The upstream problem](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LogRankConjecture.lean) uses a total Boolean function, the real rank of its 0/1 table, and a deterministic binary protocol tree. [Protocol.lean](Lean/LogRank/Protocol.lean) reproduces the upstream definitions under their original namespace and license. The compilation does not import upstream conjecture declarations. [Growth.lean](Lean/LogRank/Growth.lean) defines `LogRank.Claim` with both positive real constants outside all the finite domains. The additive constant also covers ranks zero and one.

For the following statements $r$ is the real rank and $H(r)=1+\lfloor\log_2 r\rfloor$ for $r>0$, with $H(0)=1$. Names are in `LogRank` unless specified.

| Verified entry point | Conclusion |
| --- | --- |
| [`LogRankConjecture.log_lower_bound_all`](Lean/LogRank/Growth.lean) | The textbook lower bound, including rank zero with Lean's logarithm convention |
| [`computes_rank_succ`](Lean/LogRank/RowCodes.lean) | An unconditional $r+1$ bit protocol |
| [`finite_reduction`](Lean/LogRank/RowCodesReduced.lean) | At most $2^r$ distinct rows and columns, preserving rank, cost and both cover profiles |
| [`computes_of_covers`](Lean/LogRank/Halving.lean) | Overlapping covers of sizes $n<2^t$ and $m<2^h$ yield a $2ht$ bit protocol |
| [`computes_cover_height`](Lean/LogRank/LargeBlockLibrary.lean) | If $n+m\le 2^h$, the cost is at most $h(H(r)+1)$ by choosing a side at each rank reduction |
| [`claim_iff_covers`, `claim_iff_width`](Lean/LogRank/Criteria.lean) | Equivalence with a uniform $2^{A H(r)^p}$ bound on both rectangle covers, or on the nonnegative width of the 1-matrix over all tables |
| [`claim_iff_half`](Lean/LogRank/CriterionHalf.lean) | Equivalence with the one-sided condition below |

For each rank cap $R$, put $k=2^{A H(R)^p}$. In every table of rank $r\le R$, choose a side before seeing the private inputs. **Every** subset of the chosen side must contain a subset of relative size at least $1/k$ of rank at most $\lfloor(r+1)/2\rfloor$ against **all** inputs on the opposite side. The choice can differ between tables. Proving this for some fixed $A,p$ is still required. A proof of equivalence supplies no such constants.

## Relation to the monograph

Chapter 7 of [Structural Competition in Computation](https://doi.org/10.5281/zenodo.25578336) treats a finite menu fixed before the target. Here the target is a cell of a given color and a strategy is an arbitrary legal monochromatic rectangle. Distinct cells have separated real codes. A common zero marker handles empty colors, empty rectangles and empty domains. [`covers_iff_menu`](Lean/LogRank/Menu.lean) invokes `StructureCompetition.W_le_iff_closed_nbhd_cover` to identify coverage by $k>0$ rectangles with zero menu error. [`claim_iff_menus`](Lean/LogRank/Criteria.lean) applies the identification to the original bit model. The two directional matchings in [`MenuObservation.half`](Lean/LogRank/MenuStable.lean) may use different partners. The threshold $1/2$ still detects coverage under errors smaller than $1/4$ in that model.

The monograph supplies the quantitative language and the finite-cover theorem. A bound on menu size as a function of the ordinary real rank is a further mathematical input. The nonnegative width predicate is imported from [PolygonXC](../PolygonXC/Lean/PolygonXC/Basic.lean).

## Provenance and checks

The two-cover simulation follows Aho, Ullman and Yannakakis. The rank reduction is related to Nisan and Wigderson, as presented in [Lovett](https://arxiv.org/abs/1306.1877). In particular [Song and Zhang, Lemmas 4.37–4.38](https://www.microsoft.com/en-us/research/wp-content/uploads/2026/12/log_rank_o_1_bound_2026.pdf) already use a choice of one side and a cover by lower-rank strips. The Lean statements here concern 0/1 rank and include a symmetric potential using both colors. The subpolynomial estimates in that work and in [Luo](https://hexagonmath.org/2612.02635v1) are distinct from the polylogarithmic target. The estimates are not assumptions or outputs of this build.

The [pinned toolchain](Lean/lean-toolchain) is Lean 4.37.1. Run the commands from `LogRank/Lean` with the relative paths of the sibling projects preserved.

```sh
lake exe cache get
lake build LogRank
python3 verify.py --fresh
```

[verify.py](Lean/verify.py) rebuilds all local modules reachable from the root in an empty output directory, checks pinned dependency revisions, and enables `--trust=0` and fatal warnings. [Audit.lean](Lean/Audit.lean) checks the transitive axiom sets of every local declaration against `propext`, `Classical.choice` and `Quot.sound`, and traces selected proof dependencies. The script replays the local modules and, with `--fresh`, invokes the Lean checker from an empty kernel environment on the complete import chain. See the [verification log](Verification/replay.txt). The checker still relies on Lean's kernel and the stated foundations.
