# Finite decisions in the coin-line ReLU model — Lean reproduction

Minrui Xu, [v1 preprint](https://doi.org/10.5281/zenodo.25085779).
Corresponding contribution: [MAIS #72](https://github.com/Math-for-AI-Safety/MAIS/issues/72).

| Paper statements | Lean coverage |
| --- | --- |
| §§1–2 | Original simultaneous logistic update, strict ReLU/probe, finite-time laws and no ties at positive variance. |
| §3 | Zero-diversity two-way finite decision, effective certified limiting probability, and the stated large-step formula. |
| §4 | Positive-diversity W/F dynamics including pure-row survival and finite death, Gaussian freezing bound, and finite-step probe error on F. |
| §4, named supplementary results | L=4 width-two strict D/E/C/W event with eventual stable decision and probability at least 0.194796, and conditional eventual single-live results for L=4,5,8,16 with original hypotheses. |

This is not the separate O8 parity manuscript, the open unrestricted positive-diversity limit, or the other numerical tables in the supplement. The basin bound is not a success probability. The probability algorithm is provably terminating at any stated positive tolerance; the small optional smoke test is deliberately coarse.

## Reproduce
Install elan (Lean/Lake), Git, Bash, sha256sum and Python 3. Run **bash replay.sh** here. Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 are pinned. All modules are checked in a fresh output directory; the 14 certificate blocks run serially with one Lean thread, avoiding a monolithic high-memory build. Paper.lean is the joint entry; the script checks 23 target axiom reports and rejects sorryAx. Optional **RUN_SMOKE=1 bash replay.sh** also evaluates the small exact-rational example. This ZIP omits prebuilt proof objects. The independent Lean run used --trust=0 with the pinned dependencies. The formalization and verification are AI-assisted, not human peer review.
