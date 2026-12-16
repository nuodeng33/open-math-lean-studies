# MAIS-O4: Coherence caps for tied ReLU reconstruction

Lean formalization of the mathematical results in §§1–5 of [the v1 manuscript](https://doi.org/10.5281/zenodo.25085723), associated with [MAIS issue #63](https://github.com/Math-for-AI-Safety/MAIS/issues/63).

PDF SHA-256: `916a29710fbc97903d326b5ae4dac4d4788168fa18990c7efe1da98d4b695205`.

## Proof map

The 124 Lean sources are exactly the local import closure of [MAISO4Main.lean](MAISO4Main.lean). It collects 27 axiom checks. All names below are in `MAIS.O4`. The model uses the original product law, expected **total** squared error, shared weights, and normalized absolute column inner products. Vanishing columns are permitted.

| Section | Main declarations | Content |
|---|---|---|
| §1, Theorem 1 | [Rank.attainment, Rank.theorem1](MAISO4Compact.lean) | Attainment at every cap, the exact below-cap baseline, strict drop at 1/n, and existence and lower bound of the critical cap. |
| §2, Proposition 2 | [Rank.proposition2](MAISO4Rank.lean) | Full rank of every optimizer and the equivalence between leaving the span and zero row error, including the exact Gram row and bias. |
| §2, continuation | [Rank.unique_block](MAISO4Block.lean) | The stress identities, the common minimal dependence support at one excess, nonzero inner products there, and orthogonal singletons outside it. |
| §3, dense comparison | [Rank.trial_network](MAISO4Trial.lean), [Dense.Pack.dense_bound](MAISO4Central.lean), [Dense.dense_side](MAISO4DenseSide.lean) | Exact trial 1073/12960, dense three-feature lower bound 1/12−272/10⁶, margin 103253/40500000000, and support of size at least four at S ≤ 1/16000. |
| §4, critical cap | [Select.E.val_loss](MAISO4CompiledRisk.lean), [Select.selector](MAISO4Selector.lean) | Exact integration, finite stationarity and feasibility rule at algebraic S, and the squared-cap projection [c*²,1]. |
| §5, fixed-density optimum | [Endpoint.high_sparse](MAISO4Optimizer.lean), [Endpoint.Approach.selected](MAISO4ChartWinner.lean) | All unrestricted minimizers at sufficiently high sparsity, and the rescaled limit of constrained optimizers. |
| §5, expansion | [Endpoint.fixed_density](MAISO4Expansion.lean), [Endpoint.angular](MAISO4Cosine.lean), [Endpoint.contributions](MAISO4Contributions.lean) | The optimized expansion through (1−c)³ᐟ². First c↑1 at fixed q, then q↓0: k/q→1/3 and d/q²→√2/8. The angular cubic contributions divided by q² tend to 1/8, −1/48, −1/24 and a zero residual. |
| §5, obstruction | [Endpoint.no_finite_partition](MAISO4Main.lean) | No left analytic extension at 1. Even branches required to agree only in the interiors and to be analytic only at the right endpoints cannot form the prescribed finite partition. |

The dense lower bound uses finite cone certificates checked in Lean. No external computational result is a premise. For §4 the argument directly uses the W,b entries and a stronger local-minimum guard rather than enumerating all stationary saddles. This is a finite mathematical selector, not a standalone number-field root isolator. The external phase diagrams and candidate pentagon result cited in the historical paragraph of §1 are not claimed as new theorems here.

## Reproduction

Use Lean 4.24.0 and the locked mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The source manifest is in dependency order.

```sh
sha256sum -c sources.sha256
lake exe cache get
lake build MAISO4Main
```

For serial kernel replay in a fresh checkout, after fetching the dependencies:

```sh
set -eu
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
while read -r hash file; do
  lean -j2 --trust=0 -o "${file%.lean}.olean" "$file"
done < sources.sha256
```

The first six modules and the nine algebraic modules from MAISPolynomialBranches through MAISRealQuantifierElimination preserve prior source files at revisions `745562ac2ffcbf5ee8d968201a86e17617eabb0f` and `942a443e9148528cafe9153993db879b139eb929`, respectively. No generated object files are needed.

For an isolated replay with source hashes and the axiom gate, run `bash replay.sh`; it builds into a fresh output directory. An offline Mathlib cache from the pinned version can be supplied in `REPLAY_LEAN_PATH`.
