# Clipped projections in bottleneck ReLU reconstruction

Registry preparation for the [published paper and Lean package](https://doi.org/10.5281/zenodo.25295373). See [the original statement crosswalk](UPSTREAM-REPLAY.md).

The Lean/Mathlib versions are pinned. The nine numbered results have ten verification endpoints because the one-row and multi-row jump results are separate. The proof is in the dependency closure of `MAISClippedPaper`. The independent `Challenge` gives the statements without their proofs; the Solution never imports it. The high-sparsity root's exact equality to the original choice is proved as `optRoot_eq_original_choice`.

```sh
lake build MAISClippedPaper
lake env lean --trust=0 MAISClippedPaper.lean
```

Use the supplied Comparator manifest for independent statement and kernel validation; this source branch alone is not a Registry registration.
