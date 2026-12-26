# TR-10 stability extension

Independent AI source review, 26 December 2026

**Finding.** I found no mathematical gap or circular assumption in the extension. In `TensorFrontiers.TR10.Stability.every_dimension`, the only hypothesis is `9215 ≤ m` for a natural number `m`. For each such dimension there exists a symmetric cubic with rational entries and all m variables essential. Its ordinary complex border rank is m. Its symmetric complex border rank s satisfies m < s ≤ 4m. This gives counterexamples to the universal equality in the TR-10 README at order three. It leaves the exact value of s and smaller dimensions open in this theorem.

**Rank definitions.** The two sets in `Entrywise` require one sequence of decompositions to converge at every entry. Ordinary factors vary independently. Symmetric terms use one vector in all slots and an arbitrary complex coefficient. Zero terms allow all smaller budgets. These are the README's Euclidean approximation models. Rationality concerns the target alone.

**Induction and cancellation.** `first` uses the concrete `exampleData` in 10643 coordinates, its 9215-term ordinary limit, rigidity, rational entries and the certificate excluding escape. Each step appends a unit cube and an ordinary term. The minor gains a unit pivot. Vanishing mixed entries separate square directions and force tangents to stay in their own block. Evaluating a cubic relation on the new axis forces its new coefficient to vanish. Restriction to the old block preserves the exclusion from the fixed cubic span.

For a hypothetical symmetric limit at the enlarged budget, `Normalize.matched` uses the minor, compactness and the tangent test against collisions to match all labels, including the new unit vector e. This step needs no prior rank gap. With a column a tending to e, the map x ↦ aₑ x_old − xₑ a_old kills a exactly. Applying it in all three slots depends continuously on a and the whole approximating tensor, so unbounded individual weights cause no problem. At e it recovers the original tensor. The remaining terms contradict the preceding witness. This argument requires no general additivity principle.

**Dimension and minima.** The minor and ordinary upper bound force slice dimension m. `Compress.image` selects the same coordinates in all slots and supplies a simultaneous linear reconstruction, preserving both border predicates at every budget. Selection preserves rational entries. Independent first slices and symmetry give conciseness in every slot. Polarization gives the finite bound 4m, and monotonicity excludes every symmetric budget up to m.

**Scope.** I reviewed the five files below and traced relevant imported definitions and proofs against the supplied TR-10 README. I did not compile Lean, replay the kernel, or independently recheck every finite certificate in the base construction. This is an AI source assessment.

## Reviewed files

SHA-256 of UTF-8 source with LF line endings under `TensorFrontiers/TR10/Stability/`.

| File | SHA-256 |
| --- | --- |
| `Basic.lean` | `062c41c257eca6ae30e1a8775450aa03da77db7fc8d3fbf571c44ba783e3951e` |
| `Rigid.lean` | `1ac9ea7122b15d5f5cff7c167e27398884b0433f43c333ff8df6882ec6d55dbd` |
| `Cancel.lean` | `70d7c5390ffbb753d72011385f7b580a7b2f8b8bf3012d967c1fdc29d49d5cf5` |
| `Ordinary.lean` | `89d0b9387aaa1830842b379eb0fa86dee8f8fda08262a08fa505b4ed64a249c6` |
| `Every.lean` | `0d7b2370d885d848a11e6ad477ebf2d3a7f32fc2204b29ed1719dd120652c22c` |
