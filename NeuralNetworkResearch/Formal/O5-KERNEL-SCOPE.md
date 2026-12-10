# O5 kernel verification checkpoint

Publication acceptance for the O5 extension requires a Lean theorem at the level of the original finite-group model and measurable trajectory selection. Rebuilding a conditional lemma with `--trust=0` checks the lemma and all of its imported declarations. Its mathematical hypotheses are still part of the statement. Neither a conditional lemma nor a classical proof review counts as an end-to-end certificate.

## Checked components

- `MAISSelectionRadial` defines the actual centered cross-entropy ray and the Clarke covectors as the closed convex hull of reachable Fréchet derivatives. Their radial evaluation is exact, including at zero gates. It also proves that a nonzero Clarke-critical parameter with positive decay has a nonzero centered logit tensor.
- `MAISSelectionVariance` checks the derivative of the softmax tilt as a nonnegative variance. It proves convexity of the exact loss along squared scale and nonnegativity of the derivative of the loss quotient at positive scale.
- `MAISSelectionFace` checks the tangent line through a tied ReLU gate. Its tangent evaluation theorem holds for the actual Clarke covectors, by passing to one recurring mask along the reachable sequence and then taking the closed convex hull.
- `MAISSelectionNonzeroLimit` checks convergence of the normalized centered tensor and its actual character weights, given a parameter limit that is nonzero and Clarke critical.
- `MAISSelectionRelativeFlow` checks the integral of the derivative of a Lipschitz scalar path, the derivative on arbitrary time-level sets, finite-branch chain rules, and late flat-face identification under the stated piecewise-linear evolution hypotheses. These are ingredients of the exponential-cancellation proof.
- `MAISSelectionFiniteDescent` proves finite termination of the decreasing-rate construction given the analytic extraction certificates, and verifies the normalized-tensor limit when the auxiliary scalar dominates. `MAISSelectionSlowTime` proves the integrated reciprocal and logarithmic clock bounds from the radial equation under the prescribed positive coefficient bounds.
- `MAISSelectionEndpoint` gives the spectral variance bound with a finite eigenvalue gap and the stabilization of a finite key set. `MAISSelectionLaw` derives the countable threshold exceptions and convergence of the probability of every key-set event from measurable pointwise convergence of the weights.
- `MAISSelectionSupport` verifies the spike and finite spectral threshold bound under the regular-character identity. `MAISSelectionCutoff` verifies the width-one contraction using orthonormal character data, the orbit-size-to-degree implication using independent occurring weights, and the exact cutoff arithmetic.

## Zero-trust replay

From this directory, build with the pinned `lean-toolchain` and `lake-manifest.json`, then run `lake env lean --trust=0 O5KernelCheckpoint.lean`. This rechecks imports and prints the axioms of the checkpoint theorems. [Executed checkpoint](verification-o5-kernel-checkpoint.txt).

## Remaining connections

The final theorem still needs a checked proof from the actual absolutely continuous Clarke trajectory to the energy and angular equations almost everywhere, compact parameter convergence, the full exponential-mode construction and descent, and the resonant quartic finite-length estimate. The classical proof uses Łojasiewicz inequalities for both convergence of the parameters and the polynomial on a face eigensphere. No matching proved declaration for these uses was found in the pinned Mathlib tree. They are obligations of the formal proof, not axioms to add. The quadratic proof also needs its analytic inverse-time continuation and the first-nonzero-term tensor argument formalized. The finite support statement still needs its Gaussian probability bridge. The explicit cutoff still needs the concrete nonabelian representation data and a connection to the original probability model.

For release, build from pinned Lean and Mathlib input, recheck imported declarations with `lean --trust=0`, and report the axiom list of the final theorems, including transitive dependencies. The expected standard Mathlib foundations for the current modules are `propext`, `Classical.choice`, and `Quot.sound`. Custom axioms, `sorryAx`, or a hypothesis that supplies the main asymptotic conclusion do not meet this requirement.
