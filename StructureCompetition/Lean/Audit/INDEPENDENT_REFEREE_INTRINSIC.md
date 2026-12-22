# Independent Referee & Clean-Room Verification Report — `StructureCompetition` (`INTRINSIC.md`)

- **Date**: 2026-12-22 (UTC+8)
- **Target**: `/workspace/monograph-lean437/` (Lean `4.37.1`, Mathlib `v4.37.1`, rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Reference Manuscript**: `/tmp/mf25-repo/StructureCompetition/INTRINSIC.md` (commit `3ae3a2efe7c9eed3c29a8ddf8e83fa30abbb0704`)
- **Gate 2 (Non-Author Clean-Room Verifier) Verdict**: **PASS**
- **Gate 3 (Independent Mathematical & Lean Referee) Verdict**: **PASS** (0 blockers; 3 minor non-blocking polish items)

---

## Gate 2: Non-Author Clean-Room Verification

### 1. Clean-Room Build
- Copied `/workspace/monograph-lean437/` (excluding `.lake`) to `/tmp/cleanroom-intrinsic/` via `tar`, with `.lake/packages` symlinked read-only to `/workspace/monograph-lean437/.lake/packages`. Did **not** touch `/workspace/monograph-lean437/.lake`.
- Toolchain confirmed: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`.
- Executed `lake build StructureCompetition Audit`:
  - **Exit code**: `0`
  - **Errors**: `0`
  - **Warnings**: `0`
  - All 12 project `.lean` files built cleanly from scratch in the clean room.

### 2. Kernel `--trust=0` Verification
Executed `lake env lean --trust=0` individually on all 12 `.lean` files in `/tmp/cleanroom-intrinsic/`:
- `StructureCompetition.lean`: **PASS** (exit 0, 0 warnings)
- `Audit.lean`: **PASS** (exit 0, 0 warnings)
- `StructureCompetition/Basic.lean`: **PASS**
- `StructureCompetition/MenuError.lean`: **PASS**
- `StructureCompetition/FiniteCover.lean`: **PASS**
- `StructureCompetition/OpenLocus.lean`: **PASS**
- `StructureCompetition/Components.lean`: **PASS**
- `StructureCompetition/Presentation.lean`: **PASS**
- `StructureCompetition/NormRobustness.lean`: **PASS**
- `StructureCompetition/Perturbation.lean`: **PASS**
- `Audit/Axioms.lean`: **PASS**
- `Audit/Statements.lean`: **PASS**

### 3. Automated Token & Axiom Scan
- Regex scan across `StructureCompetition.lean`, `Audit.lean`, `StructureCompetition/`, `Audit/` for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `partial`, `sorryAx`, `extern`, `set_option.*false`: **0 matches**.
- Line-by-line audit of `Audit/Axioms.lean` output: all **39** `#print axioms` declarations depend **strictly** on `[propext, Classical.choice, Quot.sound]`. Zero unexpected axioms, zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler`.

---

## Gate 3: Independent Mathematical & Lean Line-by-Line Audit

### 1. Definitional Fidelity & Edge-Case Audit

| Component | File | Verdict | Audit Findings |
| --- | --- | --- | --- |
| `closedAttainable`, `globalClosure`, `strategyErr`, `menuPointErr`, `menuErr`, `W`, `W_inf`, `E_fixed`, `Gamma` | `Basic.lean` | **PASS** | Exact match to §1 of `INTRINSIC.md`. Potential Mathlib edge-case traps (`Metric.infDist x ∅ = 0`, `sSup ∅ = 0`, `sInf ∅ = 0` for `j = 0` or `K = ∅`) are properly guarded across all downstream theorems via `1 ≤ j`, `IsCompact K`, `K.Nonempty`, `[Nonempty ι]`, and `∀ h, (S h).Nonempty` (or `0 ∈ B h`). |
| `IsOpenAtInTarget`, `openLocus`, `robustLocus`, `restrictToTarget` | `OpenLocus.lean` | **PASS** | `f '' U ∈ nhdsWithin (f p) (closure (Set.range f))` faithfully captures pointwise openness into `L = closure (range f)` with its subspace topology (since `f '' U ⊆ L`). Characterized as the largest open subset of `P` on which `f → L` is open. |
| `RealNorm X`, `WithNorm N`, `W_norm`, `W_inf_norm` | `NormRobustness.lean` | **PASS** | `RealNorm X` bundles the exact real norm axioms (triangle inequality, absolute homogeneity, definiteness). `WithNorm N` installs `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ` without typeclass diamonds, and tests on the exact unit sphere `Metric.sphere (0 : WithNorm N) 1 = {x | N x = 1}`. Quantifies over **all** real norms on `X`, including non-Euclidean and non-smooth norms. |

### 2. Item-by-Item Theorem Audit

| Manuscript Reference | Lean Declaration(s) | Verdict | Detailed Notes |
| --- | --- | --- | --- |
| §1 1-Lipschitzness | `lipschitzWith_strategyErr`, `lipschitzWith_menuPointErr`, `lipschitzWith_infDist_globalClosure` | **PASS** | Exact 1-Lipschitz proofs in arbitrary `PseudoMetricSpace X`. (Minor hygiene: `lipschitzWith_infDist_globalClosure` is in `Audit/Statements.lean` but not explicitly listed in `Audit/Axioms.lean`; transitively audited via `exists_max_infDist_globalClosure`.) |
| §1 Compact attainment | `exists_max_menuPointErr`, `exists_max_infDist_globalClosure` | **PASS** | Proves attainment of both maxima on nonempty compact `K`. |
| §1 Monotonicity & `W_j ↓ W_∞` | `W_antitone`, `tendsto_W_atTop` | **PASS** | Holds for arbitrary (including infinite) `[Nonempty ι]` via compact finite subcover of `{x | e_h(x) < W_∞ + ε/2}`. |
| §1 Non-attainment & arbitrary split examples | `nonattainment_example`, `arbitrary_split_example` | **PASS** | Exact match to `K = [0,1]`, `B_i = [0, 1 - 1/(i+1)]` and `K = {-1, 1}` split at `0`. |
| §1 Finite-family attainment & closed `t`-nbhd cover | `exists_attaining_menu`, `W_le_iff_closed_nbhd_cover` | **PASS** | Exact equivalence for finite nonempty `ι`, nonempty compact `K`, `j ≥ 1`. |
| §1 `W_∞ = 0 < W_1` iff `K ⊆ L ∧ ∀ h, ¬ K ⊆ B_h` | `W_inf_eq_zero_and_W_one_pos_iff` | **PASS** | Properly upgrades from `PseudoMetricSpace` to `MetricSpace` so `infDist x B = 0 ↔ x ∈ B` for closed `B`. |
| §1 Private targets & maximal `B_h` | `private_target_characterization`, `W_eq_of_mutual_domination`, `exists_maximal_closedAttainable` | **PASS** | Includes the relatively open neighborhood `K ∩ U` missed by all other `B_{h'}`. |
| §2 Largest open locus | `isOpenMap_restrictToTarget_robustLocus`, `subset_robustLocus_of_isOpen_isOpenMap` | **PASS** | Unconditional in general topology. |
| §2 Theorem 1 (Maximal strategies) | `theorem1_component_isOpen_isPathConnected`, `theorem1_closed_outputs_cover`, `theorem1_maximal_strategies` | **PASS** | Pure topological core proved unconditionally under explicit hypotheses (`LocallyPathConnectedSpace P`, `Finite (ConnectedComponents (robustLocus f))`, `closure (f '' R_f) = L`). Allows `A h ⊆ closure (componentSet f c)` as in manuscript. Honestly marked `条件完成` in `FORMALIZATION_STATUS.md` because semialgebraic Hardt triviality is not in Mathlib. |
| §2 Theorem 2 (Presentation invariance) | `theorem2_openLocus_comp`, `theorem2_robustLocus_comp`, `theorem2_component_maps_into`, `theorem2_errors` | **PASS** | Exact identities `O_{f∘q} = q⁻¹ O_f`, `R_{f∘q} = q⁻¹ R_f`, monotonicity `W_j(f) ≤ W_j(f∘q)`, `W_∞(f∘q) = W_∞(f)`, and full equality of distinct closed component outputs and all `W_j` under component surjectivity. |
| §2 Theorem 2 sufficient conditions (a)–(c) | `component_surj_of_connected_fibers`, `component_surj_of_isProperMap`, `component_surj_of_isProperMap_locallyConnected`, `component_surj_of_isCoveringMap` | **PASS** | (a) requires zero local connectedness; (b) uses `IsProperMap.isClosedMap` + openness of upstairs component (automatic under `LocallyConnectedSpace P'`); (c) uses `LocallyConnectedSpace P` via evenly covered connected neighborhoods. All hypotheses transparently documented in `AUDIT_NOTES.md`. |
| §2 Open surjectivity counterexample | `open_surjective_counterexample` (`Presentation.lean:458–468`) | **MINOR FIX** | Proves `Continuous q ∧ IsOpenMap q ∧ Surjective q` and `W (fun _ : Unit => univ) K 1 = 0 ∧ W (fun b : Bool => if b then U₁ else U₂) K 1 = 1/2`, but does not formally equate those two families with the component families `fun c => id '' componentSet id c` and `fun c' => (id ∘ q) '' componentSet (id ∘ q) c'`. Mathematically immediate, so non-blocking, but should be tightened to bind `q` directly to the `W` statements. |
| §3 Theorem 3 (Norm-robust strict advantage) | `theorem3_norm_robust_strict_advantage` (`NormRobustness.lean:403–588`) | **PASS** | **Flagship theorem — rock-solid.** Quantifies over all `N : RealNorm X`, handles non-symmetric closed cones containing `0` in finite-dimensional `X ≠ 0`, explicitly constructs `N(x) = |φ x| + M ‖x - (φ x) • u‖` handling both signs of `φ y`, and proves both directions for every `j ≥ 1`. |
| §3 Smooth-norm boundary theorem & corollary | `boundary_smooth_norm_iff_span`, `smooth_norm_strict_advantage_of_span` (`NormRobustness.lean:596–854`) | **PASS** | Proves `W_∞ < 1 ↔ span (⋃ B_h) = ⊤` and `W_∞ < 1 = W_j` for centrally symmetric cones and norms differentiable off zero. Strictly stronger than manuscript by dropping the unnecessary `IsClosed (B h)` hypothesis (honestly noted in `AUDIT_NOTES.md`). |
| §3 Norm equivalence & comparable norms | `RealNorm.equiv_ambient`, `comparable_norms_error_le` (`NormRobustness.lean:146–257`) | **MINOR FIX** | `RealNorm.equiv_ambient` is complete. `comparable_norms_error_le` proves the upper factor `≤ (C / c) * ...`; adding the symmetric lower factor `(c / C) * ... ≤ ...` (immediate 2-line corollary by swapping `N₁, N₂`) would match the manuscript's two-sided phrasing ("between `c/C` and `C/c`"). |
| §3 Perturbation stability | `W_perturbation_bound`, `W_inf_perturbation_bound`, `Gamma_perturbation_bound` | **PASS** | Proves `|W_j(S₁,K₁) - W_j(S₂,K₂)| ≤ η + δ`, `|W_∞(S₁,K₁) - W_∞(S₂,K₂)| ≤ η + δ`, and `|Γ(S₁,K₁) - Γ(S₂,K₂)| ≤ 2(η + δ)` under uniform distance-function error `η` and Hausdorff test-set error `δ`. |
| §3 Radius-2 cone truncation | `infDist_eq_inter_closedBall_two` | **PASS** | Exact match for `0 ∈ B` and `‖x‖ = 1` in any `SeminormedAddCommGroup X`. |
| §3 Cubic perturbation counterexample | `cubic_zero_robustLocus`, `cubic_perturbation_counterexample` (`Perturbation.lean:216–556`) | **MINOR FIX** | Purely algebraic proof of `O_{f_a} = R_{f_a} = {-r, r}ᶜ`, exact closed images `(-∞, b]`, `[-b, b]`, `[-b, ∞)`, `W_∞ = 0`, and `W_1 = Γ = 1 - b` for `0 < a < 1` (and `O_{f_0} = R_{f_0} = ℝ`). Like `open_surjective_counterexample`, connecting `S` explicitly to `fun c => f '' componentSet f c` (and stating `W_1 = Γ = 0` at `a = 0`) would close the last cosmetic gap. |

### 3. Honesty Audit of `FORMALIZATION_STATUS.md` and `AUDIT_NOTES.md`
- **Verdict**: **PASS**.
- Every `端到端完成` vs `条件完成` label in `FORMALIZATION_STATUS.md` matches the actual Lean signatures and proofs. No open or external mathematical theorem is disguised as a structure field, typeclass, or hidden premise; the sole conditional theorem (Theorem 1's semialgebraic Hardt input) is explicitly separated and honestly labeled `条件完成`.

---

## Summary of Minor Non-Blocking Polish Items
1. `Presentation.lean:458–468` (`open_surjective_counterexample`): tie the two `W` equalities directly to `componentSet id` and `componentSet (id ∘ q)`.
2. `NormRobustness.lean:248–257` (`comparable_norms_error_le`): add the 2-line two-sided corollary giving both `(c / C)` and `(C / c)` bounds.
3. `Perturbation.lean:216–273` (`cubic_zero_robustLocus`, `cubic_perturbation_counterexample`): tie `S` explicitly to `componentSet f` and include `W_1 = Γ = 0` at `a = 0`.
4. `Audit/Axioms.lean`: add `#print axioms lipschitzWith_infDist_globalClosure` for 100% 1-to-1 parity with `Audit/Statements.lean`.

**Final Decision**: Both **Gate 2 (Clean-Room)** and **Gate 3 (Independent Referee)** **PASS**. The formalization of `INTRINSIC.md` is monograph-grade and ready to proceed to Gate 4 (Blind Review).
