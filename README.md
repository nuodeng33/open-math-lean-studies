# Clipped projections in bottleneck ReLU reconstruction

This is a Lean 4.37.0-rc1 port of the [pinned predecessor reproduction package](https://github.com/nuodeng33/open-math-lean-studies/tree/5ae7ec82207dc7e68d086d2a504a06905e61258a/NeuralNetworkResearch/release/clipped-projections). The predecessor ZIP SHA256 is `6c4a86b4d58970884385a78ad7dbe1f96f818df58bf923079c4e0cd3db7bdb96`. The port reuses the population-frontier formalization and includes changes to Lean modules and proof scripts. It is not a claim that the mathematical frontier proof is new here. The project preserves CC BY 4.0.

The [v1 mathematical manuscript](https://doi.org/10.5281/zenodo.25040600) is the source of the numbering in the [historical statement crosswalk](UPSTREAM-REPLAY.md). The [v2 record](https://doi.org/10.5281/zenodo.25295373) is the newer paper and Lean-reproduction deposit. The historical `replay.sh`, Lean 4.24.0 pins, and archive hashes describe the earlier reproduction, not this registry port. The motivating MAIS problems are [O48](https://github.com/Math-for-AI-Safety/MAIS/issues/58) and [O49](https://github.com/Math-for-AI-Safety/MAIS/issues/60).

## Verified scope

- Clipping reduces projection risk and changes the alignment frontier. Theorem 3 proves the right-hand limits. Its width-one statement gives an **upper bound**, with s > 3/7 sufficient for a strict jump. The wider jump holds for interior s when 2 ≤ k < m.
- Proposition 4 gives two full-rank local minima with different alignments. Theorem 5 supplies bounds for the tied infimum, not an equality claim. Theorem 8 instead establishes the exact optimum and classifies its minimizers for m = 2n at sufficiently high sparsity.
- Proposition 9 proves the scalar recovery comparison. Open questions in §6 are outside scope. The high-sparsity root agrees with the manuscript's choice by `optRoot_eq_original_choice`.

The nine numbered results have ten verification endpoints in `comparator.clipped.json`, since the width-one and wider jumps are separate. Solution `MAISClippedPaper` does not import the independent `Challenge`. From this project directory, under the committed Lean and Mathlib pins:

```sh
lake build MAISClippedPaper
lake env lean --trust=0 MAISClippedPaper.lean
```

Use the supplied Comparator configuration for statement comparison and the Palomar verification workflow for official verification. Neither a local build nor the previous snapshot's report establishes verification at a revised commit.
