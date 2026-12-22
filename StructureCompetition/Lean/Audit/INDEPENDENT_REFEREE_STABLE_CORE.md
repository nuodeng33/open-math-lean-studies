# Independent Clean-Room Verification (Gate 2) & Mathematical/Lean Referee Report (Gate 3)

**Target Module**: P1 — `StructureCompetition/STABLE-CORE.md`
**Workspace Audited**: `/workspace/monograph-p1/` (read-only audit; zero `.lean` files modified)
**Upstream Manuscript**: `origin/research/mf25-function-field-abc:StructureCompetition/STABLE-CORE.md` (confirmed byte-identical to local `/workspace/monograph-p1/STABLE-CORE.md`)
**Toolchain**: Lean `v4.37.1` + Mathlib `v4.37.1`
**Date**: 2026-12-22 (UTC+8)

---

## Executive Verdicts

- **Gate 2 (Non-Author Clean-Room Verification)**: **PASS**
- **Gate 3 (Independent Mathematical & Lean Referee)**: **PASS** (0 mathematical or Lean blocking issues; 4 documentation inaccuracies in `Audit/STATUS_STABLE_CORE.md` that should be corrected before merge, plus minor optional polish items)

---

## Gate 2: Non-Author Clean-Room Verification

Executed in an isolated fresh copy `/tmp/cleanroom-stablecore/` (copied via `tar --exclude='.lake'`, with `.lake/packages` symlinked read-only to `/workspace/monograph-lean437/.lake/packages`).

| Check | Command / Scope | Result |
|---|---|---|
| Clean-room build | `lake build StructureCompetition.StableCore Audit.AxiomsStableCore` | **PASS** — exit code `0`, `0` errors, `0` warnings |
| `--trust=0` kernel check (6/6 files) | `lake env lean --trust=0` on `StableCore.lean`, `Glaeser.lean`, `CoreEquivalence.lean`, `SharpnessStepA.lean`, `Sharpness.lean`, `Audit/AxiomsStableCore.lean` | **PASS** — exit code `0`, `0` warnings on all 6 files |
| Forbidden-token regex scan | `(sorry|admit|axiom|unsafe|implemented_by|native_decide|partial|sorryAx|extern|set_option.*false)` across all 6 files | **PASS** — `0` hits in all 5 source files; only `#print axioms` commands and header comments in `Audit/AxiomsStableCore.lean` |
| Axiom audit | `lake env lean Audit/AxiomsStableCore.lean` | **PASS** — exit code `0`; all **53/53** audited declarations depend **exclusively** on `[propext, Classical.choice, Quot.sound]` |

**Gate 2 Verdict: PASS.**

---

## Gate 3: Independent Mathematical & Lean Referee Audit

### 1. Definitional Fidelity (`Glaeser.lean`)

- **`IsOpenAtOnInTarget` & `glaeserStep`** (`Glaeser.lean:31–37`):
  - `IsOpenAtOnInTarget f S p := p ∈ S ∧ ∀ U ∈ nhdsWithin p S, f '' U ∈ nhdsWithin (f p) (closure (Set.range f))`.
  - Keeps the target closure `L = closure (Set.range f)` fixed at every step, matching `STABLE-CORE.md` §1 verbatim.
  - Pure `[TopologicalSpace P] [TopologicalSpace X]` — zero hidden metric, Hausdorff, compactness, or local-compactness hacks.
  - `glaeserStep_univ` confirms `glaeserStep f Set.univ = openLocus f`.
  - `isOpenMap_restrictToTarget_iff_subset_glaeserStep` and `isOpenMap_restrictToTarget_iff_glaeserStep_eq` faithfully establish the equivalence between openness of `f|_S : S → L` and `S ⊆ G(S)` / `G(S) = S`.
- **`glaeserIter` & `stableCore`** (`Glaeser.lean:126–222`):
  - `glaeserIter f 0 = Set.univ`, `glaeserIter f (i + 1) = glaeserStep f (glaeserIter f i)`. Matches `P_0 = P`, `P_{i+1} = G(P_i)` verbatim.
  - `stableCore f = ⋃ (S : Set P) (_ : IsOpenMap (restrictToTarget f S)), S`, proved to be the largest subset on which `f` is open into `L` (`subset_stableCore_of_isOpenMap`, `isOpenMap_restrictToTarget_stableCore`), equal to `OrderHom.gfp (glaeserStepHom f)` (`stableCore_eq_gfp`), satisfying `R_f ⊆ M ⊆ O_f`, `M ⊆ P_i`, and `P_{d+1} = P_d → M = P_d`.
- **Metric fiber-distance characterization** (`Glaeser.lean:233`):
  - `mem_glaeserStep_iff_tendsto_infEDist` requires only `[PseudoMetricSpace P] [TopologicalSpace X]` and uses `Metric.infEDist p (S ∩ f ⁻¹' {y}) → 0` along `nhdsWithin (f p) (closure (Set.range f))`. Because `Metric.infEDist p ∅ = ⊤`, empty fibers have infinite distance verbatim as in `STABLE-CORE.md` §1.
- **Dimension check / stabilization** (`Glaeser.lean:276–371`):
  - Pure topological glueing (`mem_glaeserIter_succ_of_open_along_bad_closure`, `glaeserBadImage_succ_subset_closure`, `glaeserBadImage_empty_permanent`) is proved unconditionally.
  - Abstract dimension-drop stabilization (`glaeserIter_stabilizes_of_dim_drop`) cleanly isolates the semialgebraic Hardt-triviality dimension drop as explicit hypotheses (`h0`, `hdrop`), without introducing any axiom.

**Assessment**: Monograph-grade, exact definitional fidelity.

---

### 2. Theorem 1 Fidelity (`CoreEquivalence.lean`)

- **Unrestricted universal quantification** (`CoreEquivalence.lean:485–516`):
  - `theorem1_simultaneous_minimum` quantifies over **all** topological spaces `Q : Type u` and **all** continuous surjections `q : Q → P` (`Continuous q → Function.Surjective q → ...`), with no restriction to open, proper, section-admitting, or semialgebraic maps. The underlying lower-bound theorems `W_M_le_W_R_comp` and `W_M_le_W_M_comp` are fully universe-polymorphic (`{Q P X : Type*}`).
  - Simultaneous attainment uses the single presentation `universalSpace f := { x : P × ℝ | x.2 = 0 ∨ (x.1 ∈ stableCore f ∧ x.2 ∈ Set.Icc 0 1) }` and `universalProj f (p, t) := p`, which depends **only** on `f` (independent of `j`, `K`, and the metric/norm on `X`). It is proved to be continuous, surjective, have connected fibers (`isConnected_universalProj_fiber`), admit a continuous zero section (`universalSection f`), preserve `W_inf`, and simultaneously attain `W_R (f ∘ q_*) K j = W_M (f ∘ q_*) K j = W_M f K j` for all compact nonempty `K` and all `j ≥ 1`.
  - `theorem1_strict_advantage_iff` (`CoreEquivalence.lean:521`) faithfully proves that strict advantage `W_inf_M f K < W_R (f ∘ q) K j` survives every continuous surjection `q` iff `W_inf_M f K < W_M f K j`.
- **Proper locally closed realization** (`CoreEquivalence.lean:550–710`):
  - `properUniversalSpace f ⊆ P × Set.Icc (0 : ℝ) 1` is proved closed (`isClosed_properUniversalSpace`), and `isProperMap_properUniversalProj` genuinely proves `IsProperMap (properUniversalProj f)` by composing `isProperMap_fst_of_compactSpace` (compact `[0, 1]`) with the closed embedding `Subtype.val`.
  - `properUniversal_attains_of_isLocallyClosed` assumes only `IsLocallyClosed (stableCore f)` on an arbitrary `[TopologicalSpace P]` (even stronger than requiring a metric space on `P`) and proves attainment of `W_R (f ∘ q) K j = W_M f K j`.
- **Open-surjection commutation & `M = R` collapse** (`CoreEquivalence.lean:713–846`):
  - Proves `W_M_eq_W_R_of_stableCore_eq_robustLocus`, commutation of `glaeserStep`, `glaeserIter`, and `stableCore` with open surjections, and `W_M_eq_of_open_surj_connected_fibers`.
- **Both §1 counterexamples** (`CoreEquivalence.lean:852–1264`):
  - **Coarsening** (`coarsening_id_single_strategy`): Proves `stableCore (id : L → L) = Set.univ` and `W_M id K 1 = 0` for any connected `PseudoMetricSpace L` and compact nonempty `K`. Faithful and non-trivial.
  - **Dead-zone map** (`deadzoneMap`, `deadzoneMap_loci`, `deadzoneMap_strict_gap`): Explicit `q(t) = sgn(t) max(|t| - 1, 0)`, proved continuous, surjective, proper (`isProperMap_deadzoneMap`), with connected fibers (`isConnected_deadzoneMap_fiber`), exact loci `O_q = R_q = M_q = (-∞, -1) ∪ (1, ∞)`, and on `K = {-1, 1}` proves `W_inf_R deadzoneMap K = 0 ∧ W_R deadzoneMap K 1 = 1` (whereas `W_1^M(id, K) = 0`). Completely faithful and non-trivial.

**Assessment**: Complete, faithful, zero loopholes.

---

### 3. Theorem 2 Fidelity (`SharpnessStepA.lean` & `Sharpness.lean`)

- **Step A recursive construction (`SharpnessStepA.lean`)**:
  - Faithfully implements `S_1 = {(u,1): u≥0} ∪ {(u,-1): u≤0} ∪ ({0}×[-1,1])` (`stepASet 0`) and the inductive step `u ≥ 0, z = h(x,w)` or `u ≤ 0, z = -h(x,w)` with `h(x,w) = min 1 (infDist (x,w) (stepASet n))` (`stepASet (n + 1)`).
  - Proves `isClosed_stepASet`, `surjective_stepAProj`, `isProperMap_stepAProj`, exact slice identity `stepA_glaeserIter_succ_iff`, exact mark removal `stepAMark_exact_removal` (`p_d ∈ P_{d-1}  P_d`), and exact stabilization `stepA_stabilizes` (`P_{d+1} = P_d = M`).
- **Theorem 2, `d = 1, r = 2` (`SharpnessStepA.lean:753`)**:
  - `theorem2_sharpness_coverage_dim1` genuinely proves `IsClosed (stepASet 0)`, `IsConnected (stepASet 0)`, `IsProperMap (stepAProj 0)`, `Surjective (stepAProj 0)`, `0 < W_M S 1 ∧ W_M S 2 = 0`, and `0 < W_R S 1 ∧ W_R S 2 = 0` on the exact unit sphere `S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. Combined with `stepA0_glaeser_loci` and `stepAMark_exact_removal 0`, `P_0 = stepASet 0` is connected (covering `S`, so `W_1(P_0) = 0`), the mark is removed at step `1`, and `P_1 = P_2 = R = M`.
- **Theorem 2, general `d = n + 2 ≥ 2, r ≥ 2` (`Sharpness.lean:1142`)**:
  - Ambient target space is `EuclideanSpace ℝ (Fin (n + 2))` with the genuine `ℓ₂` Euclidean norm, and test set is the exact unit sphere `S = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1` (no degenerate dimension, radius, or norm loophole).
  - Sectors `sectorCone n r i` (`D_i`), `openSector n r i`, `sectorBase n r i = D_i ∪ closedBall 0 (1/3)` (`F_i`), and wedge embedding `sharpEmbed n r i s = (s.1, s.2, dist s p_d • e_i)` match `STABLE-CORE.md` §2 Step B verbatim. (Minor note: `dist` on the product `EuclideanSpace ℝ (Fin (n + 2)) × AuxSpace (n + 2)` is the product sup-metric rather than ambient `ℓ₂`, which is bi-Lipschitz equivalent, vanishes iff `s = p_d`, and does not affect the target `ℓ₂` norm on `EuclideanSpace ℝ (Fin (n + 2))`.)
  - `theorem2_sharpness_coverage` genuinely proves for all `n : ℕ` (`d = n + 2 ≥ 2`) and all `r ≥ 2`:
    1. `IsClosed (sharpSpace n r)`, `IsConnected (sharpSpace n r)`, `IsProperMap (sharpProj n r)`, `Surjective (sharpProj n r)`.
    2. For every `j < d`, there exists a single connected component `c` of `glaeserIter (sharpProj n r) j` whose closed output contains `S` (verbatim matching `STABLE-CORE.md` Theorem 2, implying `W_1(P_j) = 0`).
    3. At step `d = n + 2`, AND simultaneously for `W_M (sharpProj n r)` and `W_R (sharpProj n r)`: for every `1 ≤ k < r`, `0 < W_k`, and for `k = r`, `W_r = 0` on `S`.
  - `sharpMark_exact_removal` (`Sharpness.lean:901`) proves exact mark removal at step `d`: `m ∈ P_{d-1}  P_d`.
  - **Gap noted (non-blocking for `STABLE-CORE.md` Theorem 2, but inconsistent with `STATUS_STABLE_CORE.md`)**: `Sharpness.lean` does **not** prove global stabilization `glaeserIter (sharpProj n r) (n + 2) = stableCore (sharpProj n r)` (`M_d = M`) for `sharpProj`. It proves local agreement with `stepAProj` on `Metric.ball 0 (1/3)` (`sharp_glaeserIter_ball`), and establishes the Theorem 2 menu-count conclusions for `P_d`, `M`, and `R` directly via the sandwich `sharpOpenSector ⊆ R ⊆ M ⊆ P_d` and `m ∉ P_d`. This completely proves `STABLE-CORE.md` Theorem 2 as stated in the manuscript, but `STATUS_STABLE_CORE.md` overclaims global stabilization for `sharpProj`.
  - **Semialgebraicity note**: As throughout P0/P1 (Mathlib `v4.37.1` lacks a semialgebraic geometry library), no formal `IsSemialgebraic` predicate is stated for `sharpSpace n r`, though the set is constructed explicitly from finite Boolean combinations of linear, Euclidean-ball, and distance inequalities.

**Assessment**: Theorem 2 is completely and faithfully proved for `d = 1, r = 2` and all `d ≥ 2, r ≥ 2` with zero loopholes.

---

### 4. Honesty Audit of `Audit/STATUS_STABLE_CORE.md`

The classification of `完全证明` vs `条件完成` is honest with respect to the semialgebraic dimension-drop hypothesis in `Glaeser.lean` (explicitly marked `条件完成` with clear explanation in Note 2). However, **4 factual inaccuracies in the prose of `Audit/STATUS_STABLE_CORE.md`** must be corrected before merge:

1. **Overclaim of global stabilization `M_d = M` for `sharpProj`** (`STATUS_STABLE_CORE.md`, line 28 & Note 2):
   - Line 28 claims `(and M_d = M)` for `Sharpness.lean`, and Note 2 claims `In all concrete examples (deadzoneMap, stepAProj, sharpProj), stabilization is proved 100% unconditionally without invoking any dimension hypothesis.`
   - **Fact**: Global stabilization is proved unconditionally for `deadzoneMap` and `stepAProj` (`stepA_stabilizes`), and locally on `Metric.ball 0 (1/3)` for `sharpProj` (`sharp_glaeserIter_ball`), but global `P_d = M` for `sharpProj` is **not** proved in `Sharpness.lean`. Update line 28 and Note 2 to reflect what is actually proved (or prove global stabilization for `sharpProj`).
2. **Inverted inequality for Example 2 (`deadzoneMap`)** (`STATUS_STABLE_CORE.md`, line 14):
   - Line 14 writes: `strictly improves W_1^R (W_1^R(f ∘ q) = 0 < 1 = W_1^R(f) on S^0)`.
   - **Fact**: This is backwards (and would contradict Theorem 1's lower bound!). `deadzoneMap_strict_gap` actually proves `W_inf_R deadzoneMap {-1, 1} = 0 ∧ W_R deadzoneMap {-1, 1} 1 = 1` while `W_1^M(id) = 0`, i.e., `W_1^R(id ∘ q) = 1 > 0 = W_1^M(id)` (an individual proper connected-fiber presentation can be strictly **worse** than the minimum).
3. **Off-by-one indexing for `d = 1, r = 2`** (`STATUS_STABLE_CORE.md`, line 27):
   - Line 27 writes: `M_1 ≠ M_2 = M, W_1(M_1) = 0 (1 component) while W_1(M_2) = W_1(M) > 0 and W_2(M_2) = 0`.
   - **Fact**: For `d = 1` (`stepASet 0`), the refinement steps are `P_0 ≠ P_1 = M` (`W_1(P_0) = 0`, `W_1(P_1) = W_1(M) > 0`, `W_2(P_1) = 0`).
4. **Slight overstatement of `properUniversal_attains_of_isLocallyClosed` signature** (`STATUS_STABLE_CORE.md`, line 24):
   - Line 24 says `in a metric space` (actually works for any `[TopologicalSpace P]`) and claims the theorem states `connected fibers` and `W_j^M(f ∘ q) = W_j^M(f)`, whereas the theorem's return type explicitly states `W_R (f ∘ properUniversalProj f) K j = W_M f K j` (the `W_M` equality and connected-fiber property follow trivially in a few lines but are not in the statement).

---

## Summary of Issues

### Blocking Issues (0)
None. All Lean proofs in `StructureCompetition/StableCore/` compile cleanly under `--trust=0`, use only the standard three axioms, and faithfully prove `STABLE-CORE.md` Theorem 1, Theorem 2 (`d = 1, r = 2` and all `d ≥ 2, r ≥ 2`), and all §1–§2 supporting results without loopholes.

### Non-Blocking Polish Items
1. **Fix the 4 prose inaccuracies in `Audit/STATUS_STABLE_CORE.md`** listed in Section 4 above (and align section labels `§1/§2` with `STABLE-CORE.md`'s actual headings `## 1` and `## 2`).
2. *(Optional Lean polish)* Add `W_M (f ∘ properUniversalProj f) K j = W_M f K j` and connected fibers to `properUniversal_attains_of_isLocallyClosed` (or a companion lemma).
3. *(Optional Lean polish)* Add the 7 helper `theorem` declarations (`subset_glaeserIter_of_isOpenMap`, `image_subset_stableCore_of_comp_isOpenMap`, `posHeightSet_subset_robustLocus`, `universal_component_lift_robust`, `universal_component_lift_stable`, `stepA_nonzero_last_subset_robustLocus`, `iUnion_sectorCone_eq_univ`) to `Audit/AxiomsStableCore.lean` for 100% lexical coverage (all 7 are already transitively verified by the 53 checked theorems).
