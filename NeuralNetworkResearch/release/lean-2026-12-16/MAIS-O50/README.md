# MAIS-O50 — Lean reproduction

Issue #61 main-body component of part (3), not the full problem or the supplemental CDF.

Install elan (Lean/Lake), Git, Bash, sha256sum, and Python 3. Run bash replay.sh from this directory. The exact Lean files are unchanged from the independently checked source. The replay checks file hashes, rebuilds in a fresh output directory using --trust=0, and checks the recorded axiom sets. Lean 4.24.0, Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. The AI-assisted verification is not human peer review.

## Statements and attribution

# MAIS-O50 · issue #61 · a Dirichlet submeasure common to every Clarke selection

[Main body, part (3)](https://github.com/Math-for-AI-Safety/MAIS/issues/61), SHA-256 5dc4c7a110f8789914e98338d36b9c9a54d98dc6ee4f2147518fc588e8f951e2. [Candidate proof](https://github.com/nuodeng33/open-math-lean-studies/blob/00210677fa7457a6035b984a4e53a768a9b710eb/NeuralNetworkResearch/MAIS-O50/INITIALIZATION-LAW.md). [A4 original privileged-basis model](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L275-L282).

* `O50Flow.lean`: the Clarke subgradient uses the support inequalities against the joint upper limit of the secants (the base point and the positive step both vary). Solutions use the standard integral formulation on every compact nonnegative-time interval, with integrable velocities in the negative Clarke subdifferential almost everywhere. `O50.slope_bound` bounds every such vector; `O50.frozen` uses a short-interval maximum displacement estimate and continuous induction instead of importing a separate Grönwall theorem.
* `O50Model.lean`: actual Euclidean weight and bias coordinates. `O50.margin` gives a uniform strict decoder margin away from zero input on the initialization event. `O50.decoder_lip` holds in the unit ball, uniformly on the entire data cube. It does **not** freeze the biases in its hypotheses.
* `O50Data.lean`: product sparse-uniform data law; adapted from the data-law portion of [Integral Ascent's MIT formalization](https://github.com/MaxwellCalkin/blank-check/tree/3ae72d9695017c2a0e1aca062873ba51000756b2/formal) with license retained.
* `O50Freeze.lean`: scalar residual bound, integrated risk, vanishing slope, and `O50.sign_freeze` under every selection. It applies even to the all-zero atom and uses no arbitrary ReLU derivative at 0. The hypotheses allow more dimensions and sparsities than required in the issue.

* `O50Signs.lean`: the centered Gaussian gives no atom at 0 for every σ > 0; reflection makes the square law independent of either sign. `Factor` is the restricted pushforward equality, stable under complements and iid products.
* `O50Weights.lean`: the product of iid Gaussian rows and an independent iid Gaussian decoder with both biases initialized to zero is linked to the physical sign predicate. `O50.joint` and `O50.event_mass` give the unchanged joint law of **all** encoder squares and the exact event mass p = 2^(−mk)[1−(1−2^(−m))^k].
* `O50Gamma.lean`: `O50.normal_square` proves that a standard normal square has Mathlib's actual Gamma(1/2, rate 1/2) law, by the density, Jacobian 2x on x > 0, symmetry and the Gamma(1/2) identity. There is no hypothesis or relabeling of squares as Gamma.
* `O50Dirichlet.lean`: symmetric Dirichlet(1/2,...,1/2) is constructed as **normalized iid Gamma draws**. Scaling by a nonzero σ cancels in each normalized row. The law Z is a pushforward of k independent Dirichlet vectors by the minimum of their coordinate maxima.
* `O50Conclusion.lean`: `O50.alignment` uses exactly the A4 convention, all nonzero weight rows (even those not firing), and 1 when W = 0. Every coordinate is nonzero almost surely at initialization. `O50.issue61` proves positivity, the event probability, all-path freezing, equality on the sign event and domination for **every Borel subset of ℝ**. In particular the conditional law on that event is Z, since its probability is strictly positive. `O50.measurable_component` gives a measurable witness of the stated mass even if no measurability of the path selection is assumed. The theorem is universal over selections satisfying the integral formulation; it does not construct a Borel selector. Nonconvergent trajectories are in no real-valued outcome event. 

**Scope:** all unconditional assertions in the main body of issue #61. The full open problem is not solved. Parts (1), (2), and the complement of the event are not targets. The issue's second paragraph ends with the submeasure and identifies the remaining open cases. The next paragraph says only “Candidate proof, two-dimensional CDF and relation to prior dead-network work” as the link title. The separate note’s §“The observed alignment” additionally states absolute continuity and support claims and, for m=k=2, p=7/256 and P(Z≤t)=1−[2−(4/π) arcsin√t]² on [1/2,1]. Those supplementary claims are **not** counted as formalized in this main-body result.

Lean 4.24.0; Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7, see included lock.
```sh
lake exe cache get
lake build
for f in O50Flow O50Model O50Data O50Freeze O50Signs O50Weights O50Gamma O50Dirichlet O50Conclusion; do lake env lean --trust=0 "$f.lean" || exit; done
```
Author-side direct kernel checks used the pinned Mathlib cache, `lean -j2 --trust=0 -o "$f.olean" "$f.lean"`. All nine files exited 0 when rebuilt from an empty author output directory. Printed axiom dependencies only propext, Classical.choice and Quot.sound. An independent kernel replay was completed for these fixed sources.
