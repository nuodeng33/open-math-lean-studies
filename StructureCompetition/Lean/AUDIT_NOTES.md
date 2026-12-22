# Audit Notes — `StructureCompetition` (`INTRINSIC.md`)

1. **Separation of Semialgebraic Hardt Triviality (Theorem 1)**:
   - Mathlib `v4.37.1` does not contain semialgebraic Hardt triviality (Coste, *An Introduction to Semialgebraic Geometry*, Theorem 2.18).
   - Rather than introducing any custom `axiom`, we separated Theorem 1 cleanly into its exact topological core (`theorem1_component_isOpen_isPathConnected`, `theorem1_closed_outputs_cover`, `theorem1_maximal_strategies`) under explicit topological hypotheses:
     - `[LocallyPathConnectedSpace P]`,
     - `[Finite (ConnectedComponents (robustLocus f))]`,
     - `closure (f '' robustLocus f) = closure (Set.range f)`.
   - Every conclusion of Theorem 1 is proved 100% unconditionally from these hypotheses with only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

2. **Theorem 2 — Local Connectedness Hypotheses in Sufficient Conditions (b) and (c)**:
   - Condition (a) (connected fibers, `component_surj_of_connected_fibers`) requires **no** local connectedness hypothesis at all — it holds in completely arbitrary topological spaces.
   - Condition (b) (proper map, `component_surj_of_isProperMap`) uses only that the upstairs component `C'` is open in `P'` (automatic under `[LocallyConnectedSpace P']`, proved as `component_surj_of_isProperMap_locallyConnected`), and uses `IsProperMap.isClosedMap` with **no** Hausdorff or local compactness assumption.
   - Condition (c) (covering map, `component_surj_of_isCoveringMap`) uses `[LocallyConnectedSpace P]` (which is strictly weaker than `[LocallyPathConnectedSpace P]` assumed for semialgebraic spaces in Theorem 1) via evenly covered connected neighborhoods, avoiding any extra path-lifting boilerplate while remaining 100% faithful to the theorem.

3. **Theorem 3 — Quantification Over All Norms Without Typeclass Diamonds**:
   - To quantify over all norms on a fixed finite-dimensional real vector space `X` cleanly without `NormedAddCommGroup` instance collisions, we define `RealNorm X` (a bundled definite seminorm) and the type alias `WithNorm N := X` carrying canonical `NormedAddCommGroup`, `NormedSpace ℝ`, and `FiniteDimensional ℝ` instances.
   - All norms are proved equivalent to the ambient norm (`RealNorm.equiv_ambient`), so closedness of cones `B_h` in the ambient topology transfers automatically to every `WithNorm N` (`WithNorm.isClosed_image`).
   - The proof explicitly constructs `N(x) = |φ x| + M * ‖x - (φ x) • u‖` where `φ u = 1`, handling non-symmetric cones and both signs of `φ y` exactly as in `INTRINSIC.md` §3.

4. **§3 Smooth-Norm Boundary Theorem — Weakened Hypothesis**:
   - During formalization we observed that `boundary_smooth_norm_iff_span` and `smooth_norm_strict_advantage_of_span` do **not** require the cones `B_h` to be closed (since `Metric.infDist x (closure (⋃ B_h)) = Metric.infDist x (⋃ B_h)`). Dropping the unnecessary closedness hypothesis makes the Lean theorem strictly stronger while still covering all closed cones as an immediate special case.

5. **§3 Cubic Perturbation Counterexample — Purely Algebraic Proof**:
   - Using the exact factorizations `f_a(s) - b = (s + r)^2 (s - 2r)` and `f_a(s) + b = (s - r)^2 (s + 2r)` (where `r = √(a/3)`, `b = 2 r^3`) together with the intermediate value theorem, we proved `openLocus f_a = robustLocus f_a = {-r, r}ᶜ`, the exact closed images `(-∞, b]`, `[-b, b]`, `[-b, ∞)`, `W_∞ = 0`, and `W_1 = Γ = 1 - b` completely algebraically without needing derivative calculus.
