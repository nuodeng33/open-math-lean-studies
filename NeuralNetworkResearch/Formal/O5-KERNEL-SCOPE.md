# O5 kernel verification checkpoint

The O5 manuscript relies on the complete classical proof and its independent AI review. End-to-end Lean is not a release condition. Rebuilding a conditional lemma with `--trust=0` checks the lemma and all of its imported declarations. Its mathematical hypotheses are still part of the statement. Neither a conditional lemma nor a classical proof review counts as an end-to-end certificate.

## Checked components

- `MAISSelectionRadial` defines the actual centered cross-entropy ray and the Clarke covectors as the closed convex hull of reachable Fréchet derivatives. Their radial evaluation is exact, including at zero gates. It also proves that a nonzero Clarke-critical parameter with positive decay has a nonzero centered logit tensor.
- `MAISSelectionVariance` checks the derivative of the softmax tilt as a nonnegative variance. It proves convexity of the exact loss along squared scale and nonnegativity of the derivative of the loss quotient at positive scale.
- `MAISSelectionFace` checks the tangent line through a tied ReLU gate. Its tangent evaluation theorem holds for the actual Clarke covectors, by passing to one recurring mask along the reachable sequence and then taking the closed convex hull.
- `MAISSelectionNonzeroLimit` checks convergence of the normalized centered tensor and its actual character weights, given a parameter limit that is nonzero and Clarke critical.
- `MAISSelectionRelativeFlow` checks the integral of the derivative of a Lipschitz scalar path, the derivative on arbitrary time-level sets, finite-branch chain rules, and late flat-face identification under the stated piecewise-linear evolution hypotheses. These are ingredients of the exponential-cancellation proof.
- `MAISSelectionFiniteDescent` proves finite termination of the decreasing-rate construction given the analytic extraction certificates, and verifies the normalized-tensor limit when the auxiliary scalar dominates. `MAISSelectionSlowTime` proves the integrated reciprocal and logarithmic clock bounds from the radial equation under the prescribed positive coefficient bounds.
- `MAISSelectionEndpoint` gives the spectral variance bound with a finite eigenvalue gap and the stabilization of a finite key set. `MAISSelectionLaw` derives the countable threshold exceptions and convergence of the probability of every key-set event from measurable pointwise convergence of the weights.
- `MAISSelectionSupport` verifies the spike and finite spectral threshold bound under the regular-character identity. `MAISSelectionCutoff` verifies the width-one contraction using orthonormal character data, the orbit-size-to-degree implication using independent occurring weights, and the exact cutoff arithmetic.
- The final component checkpoint includes the actual Clarke closed graph, the criticality of cluster points, collapse under the origin-energy bound, angular and face equations on a shrinking tail, the one-dimensional ratio trap, and the positive-gap exponential envelope. These results do not give the general trajectory convergence or the full asymptotic extraction theorem.

## Zero-trust replay

The expanded checkpoint checks the actual integrated energy equation, the physical-time normalized radial equation, the corrected slow-time quotient derivative, the projected gradient bound and its finite-length consequence, the factorized relative Taylor error for a centered gate face, and the exact finite product Gaussian measure. Nondegeneracy of the limiting law uses the checked Gaussian bridge once the trajectory events have been proved. The analytic endpoint module gives the first-nonzero-term argument for a given analytic rescaled path.

From this directory, build with the pinned `lean-toolchain` and `lake-manifest.json`, then run `lake env lean --trust=0 O5KernelCheckpoint.lean`. This rechecks imports and prints the axioms of the checkpoint theorems. [Executed checkpoint](verification-o5-kernel-checkpoint.txt).

## Remaining connections

The final theorem still needs the angular equations derived from the actual trajectories, compact parameter convergence, the construction of exponential modes for those trajectories, and the full resonant argument. The classical proof uses Łojasiewicz inequalities for both convergence of the parameters and the polynomial on a face eigensphere. No matching proved declaration for these uses was found in the pinned Mathlib tree. They are obligations of the formal proof, not axioms to add. The quadratic proof still needs its analytic inverse-time continuation justified. The finite support statement still needs the two all-time trajectory events formalized. The explicit cutoff needs the concrete nonabelian representation data and a connection to the original probability model.

For replay, use the pinned Lean and Mathlib input and recheck imported declarations with `lean --trust=0`. The released checkpoint reports the standard Mathlib foundations `propext`, `Classical.choice`, and `Quot.sound`. The remaining connections above are recorded to distinguish the classical theorem from the component certificates.
