# MAIS-O44 — Lean reproduction

Issue #64 main body only; later comments are not covered.

Install elan (Lean/Lake), Git, Bash, sha256sum, and Python 3. Run bash replay.sh from this directory. The exact Lean files are unchanged from the independently checked source. The replay checks file hashes, rebuilds in a fresh output directory using --trust=0, and checks the recorded axiom sets. Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The AI-assisted verification is not human peer review.

## Statements and attribution

# MAIS-O44 · issue #64 formalization

**Scope:** [main body only](https://github.com/Math-for-AI-Safety/MAIS/issues/64), text SHA-256 d957fcceabfc3f0563b1398ceb01cf27128ec31649bce1cfbfc05fb65fb34fd8.
[Endpoint note](https://github.com/nuodeng33/open-math-lean-studies/blob/9faa9a58b6ed291b4966dcf5a62524cff502ac26/NeuralNetworkResearch/MAIS-O44/REGULARIZATION-ENDPOINTS.md) and [domain proof](https://github.com/nuodeng33/open-math-lean-studies/blob/9faa9a58b6ed291b4966dcf5a62524cff502ac26/NeuralNetworkResearch/MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md).
No claim about a strict coherence separation, the intermediate map, the conditional pentagon result or subsequent comments.

## Obligation map

1. **Kernel-checked abstract interface.** O44Envelope.lean proves that a common compact domain dominating both loss and penalty pointwise yields attainment for every nonnegative penalty, selection of a minimum-penalty *global* unregularized optimizer, uniform convergence of penalties for all optimizer choices (one-sided bounds), and the right derivative there. For each a below the secondary optimum, the compact low-penalty set is either empty or has strictly larger minimum loss. This argument avoids a differentiable selector and uniqueness. Source SHA-256 c5d30e92f1f845f37e6b6955a16adc989309f6363cfd6b9b50d9284ea7be6c69.
2. **Kernel-checked original endpoint:** `O44.long_column` proves the one-coordinate sparse-law bound ≥v for every intercept when the squared column length a≥16/(3q). A single compactly supported truncated quadratic controls the gain by 4/(3a). `O44.delete_long` selects a single common freeze for the sum of all surviving rows by Fubini and the first moment method; separate bias adjustments use that same freeze. `O44.shorten_all` and `O44.trim_loss` reduce arbitrary parameters to a common compact search set without increasing task loss or ordered interference. `O44.physical_endpoint` proves nonemptiness for every λ≥0 and the stated right derivative over the entire original parameter space for all n<m, 0<S<1. No pre-assumed attainment or derivative.
3. **Kernel-checked explicit slice:** m=5, n=2, S=999/1000, q=1−S, v=q/3−q²/4. Strictly below (2/3)(v−q²/2−3q³/8) and above zero, `O44.small_penalty` proves that every regularized optimum beats 3v in task loss. `O44.trial_R` evaluates ordered interference as 3/2 for the equilateral triple padded by two zeros. `O44.stored_row` uses the product law (two independent other coordinates after freezing the stored coordinate) to bound each of the three stored losses by q²/6 + q³/8. `O44.trial_loss` adds exactly 2v from the two constant outputs. `O44.orthogonal_loss` bounds every orthogonal network below by (m−n)v, attained by `taskLoss_storeRep`.
4. **Kernel-checked physical tail:** for penalty >v, prove zero coherence via the lower bound L+vR≥(m−n)v and a zero-penalty storage witness. No orbit classification is needed. `O44.strict_tail` proves nonemptiness and zero maximum absolute cosine for every optimizer at every n ≤ m, 0 ≤ S < 1, λ > v. It does not assert that equality at λ=v excludes ties.

## Prior proof and license

`O44Model.lean` and `O44Tail.lean` include ported excerpts of [Integral Ascent's MIT formalization](https://github.com/MaxwellCalkin/blank-check/tree/3ae72d9695017c2a0e1aca062873ba51000756b2/formal), with license included. The choice of model, conditional variance lower bound, truncated Gram rank bound and orthogonal witness are attributed to the proof of ChengXinbu's [#37](https://github.com/Math-for-AI-Safety/MAIS/issues/37), not claimed as new O44 mathematics. Reduced imports and adjusted names for Lean 4.24; no orbit assumptions. The final `coherence` and `strict_tail` connect the result to #64.

## Reproduction

Lean 4.24.0 (797c613), mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. In a clean directory with the supplied toolchain, Lake description and lock, use:

```sh
lake exe cache get
lake build
for f in O44Envelope O44Model O44Long O44Tail O44Delete O44Compact O44Moments O44Trial; do lake env lean --trust=0 "$f.lean" || exit; done
```

**Main theorem:** `O44.issue64` in `O44Trial.lean`. The exact constant 999/1000 is real. The open interval is defined with `O44.edge` and `O44.edge_positive`; there is no numerical solver. The independent, general attainment and derivative theorem is `O44.physical_endpoint`; it allows n<2 as well. The value is an infimum over all original weights and biases. All uses of the network loss integral have a compact-support integrability proof (see `integrable_dataLaw`, `taskLoss_lower_bound` and `trial_loss`).

Author check: direct Lean 4.24.0 with the pinned Mathlib cache, in an empty output directory, rebuilding all eight files in the order above with `lean -j2 --trust=0 -o "$f.olean" "$f.lean"`. All eight exit 0. Every printed axiom summary, including `O44.issue64`, uses only propext, Classical.choice, and Quot.sound. This is an author-side local Lean check, not an external human review. The earlier endpoint and tail source was separately checked. Final independent checks are tracked outside this author branch.
