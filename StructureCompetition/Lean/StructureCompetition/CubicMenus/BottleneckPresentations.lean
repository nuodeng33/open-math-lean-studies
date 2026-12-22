module

public import StructureCompetition.CubicMenus.Presentations
public import StructureCompetition.CubicMenus.LimitCubic
public import StructureCompetition.MatrixPolynomial.CriticalErrors

/-!
# Compact operator tests over all presentations

The identity attains both minima. Any continuous surjection retaining the
input gives a lower bound comparison, including an empty family upstairs
whose extended error is infinite. The statements apply to single blocks
and to ordered finite products in the maximum operator metric.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial
open scoped Matrix.Norms.L2Operator ENNReal

/-- The domain of a competing presentation may be in any universe. -/
theorem compact_presentation_comparison {X Y Q : Type*} [TopologicalSpace X] [MetricSpace Y] [TopologicalSpace Q]
    (f : X → Y) (he : stableCore f = robustLocus f)
    (hf : Finite (ConnectedComponents (robustLocus f)))
    (hne : Nonempty (ConnectedComponents (robustLocus f)))
    {K : Set Y} (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    {q : Q → X} (hq : Continuous q) (hs : Function.Surjective q) :
    let v := ENNReal.ofReal (W_R f K j)
    extendedR f K j = v ∧ extendedM f K j = v ∧
    v ≤ extendedR (f ∘ q) K j ∧ v ≤ extendedM (f ∘ q) K j := by
  have hfm : Finite (ConnectedComponents (stableCore f)) := by rw [he]; exact hf
  have hnem : Nonempty (ConnectedComponents (stableCore f)) := by rw [he]; exact hne
  have hW := W_M_eq_W_R_of_stableCore_eq_robustLocus f he hc hk hj
  dsimp only
  refine ⟨extendedW_finite _ hc hk hj, ?_, ?_, ?_⟩
  · rw [hW]; exact extendedW_finite _ hc hk hj
  · rw [hW]; exact extendedW_lower _ hc hk j (fun _ => W_M_le_W_R_comp f hq hs hc hk hj)
  · rw [hW]; exact extendedW_lower _ hc hk j (fun _ => W_M_le_W_M_comp f hq hs hc hk hj)

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Every compact test on a single original matrix block. -/
theorem matrix_presentation_comparison (P : OddPosLeadPoly) {K : Set (HermitianMat 𝕜 n)}
    (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    {Q : Type*} [TopologicalSpace Q] {q : Q → HermitianMat 𝕜 n}
    (hq : Continuous q) (hs : Function.Surjective q) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let v := ENNReal.ofReal (W_R f K j)
    extendedR f K j = v ∧ extendedM f K j = v ∧
    v ≤ extendedR (f ∘ q) K j ∧ v ≤ extendedM (f ∘ q) K j :=
  compact_presentation_comparison (matPoly (𝕜 := 𝕜) (n := n) P) (stableCore_matPoly_eq_robustLocus P)
    (finite_connectedComponents_matPoly P) (nonempty_connectedComponents_matPoly P) hc hk hj hq hs

/-- Every compact test on the original product of matrix blocks. -/
theorem block_presentation_comparison {ι : Type*} [Fintype ι] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    {K : Set (∀ i, HermitianMat 𝕜 (d i))}
    (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j)
    {Q : Type*} [TopologicalSpace Q] {q : Q → ∀ i, HermitianMat 𝕜 (d i)}
    (hq : Continuous q) (hs : Function.Surjective q) :
    let f := blockMap 𝕜 d P
    let v := ENNReal.ofReal (W_R f K j)
    extendedR f K j = v ∧ extendedM f K j = v ∧
    v ≤ extendedR (f ∘ q) K j ∧ v ≤ extendedM (f ∘ q) K j :=
  compact_presentation_comparison _ (blockMap_loci 𝕜 d P).1 (block_components_finite 𝕜 d P).1
    (block_components_finite 𝕜 d P).2 hc hk hj hq hs

/-- Choose an endpoint witness in each block, also when a block has only one letter. -/
theorem block_sphere_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] (𝕜 : Type*) [RCLike 𝕜]
    (d : ι → ℕ) (P : ι → OddPosLeadPoly) (hd : ∀ i, 1 ≤ d i) {R : ℝ} (hR : 0 < R) :
    (Metric.sphere (0 : ∀ i, HermitianMat 𝕜 (d i)) R).Nonempty := by
  let τ := fun i => tauBall (P i) R 0 le_rfl
  have ht (i) : 1 ≤ τ i := tauBall_pos (P i) hR le_rfl
  let edge := fun i => @edgeWord (d i) (τ i)
  have bf (i : ι) : Nonempty (BlockWitness
      (compOutputs (𝕜 := 𝕜) (n := d i) (P i)) R 0 (MonoWord (d i) (τ i)) edgeWord) :=
    block_witness_exists 𝕜 (P i) (hd i) hR le_rfl
  obtain ⟨b⟩ := pi_witness (d := d) (P := P) (𝕜 := 𝕜) (edge := edge)
    hR le_rfl (fun i => Classical.choice (bf i))
  choose w hw using fun a => edgeWord_nonempty (hd a) (ht a)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨b.point w,b.boundary w ⟨i,hw i⟩⟩

universe u v

/-- Attained extended errors with the new domain in the same universe as the input. -/
def compactPresentationValues {X : Type u} {Y : Type v} [TopologicalSpace X] [MetricSpace Y]
    (f : X → Y) (K : Set Y) (j : ℕ)
    (E : ∀ {Q : Type u} [TopologicalSpace Q], (Q → Y) → Set Y → ℕ → ℝ≥0∞) : Set ℝ≥0∞ :=
  {e | ∃ (Q : Type u) (_ : TopologicalSpace Q) (q : Q → X),
    Continuous q ∧ Function.Surjective q ∧ E (f ∘ q) K j = e}

/-- The identity realizes both minima, with the original finite real value. -/
def CompactPresentationMinimum {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] (f : X → Y) (K : Set Y)
    (j : ℕ) : Prop :=
  let v := ENNReal.ofReal (W_R f K j)
  extendedR f K j = v ∧ extendedM f K j = v ∧
    IsLeast (compactPresentationValues f K j extendedR) v ∧ IsLeast (compactPresentationValues f K j extendedM) v

/-- The two presentation minima meet tolerance δ exactly at budgets of at least k. -/
def CompactPresentationThreshold {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] (f : X → Y) (K : Set Y)
    (j : ℕ) (δ : ℝ) (k : ℕ) : Prop :=
  (sInf (compactPresentationValues f K j extendedR) ≤ ENNReal.ofReal δ ↔ k ≤ j) ∧
  (sInf (compactPresentationValues f K j extendedM) ≤ ENNReal.ofReal δ ↔ k ≤ j)

theorem compact_presentation_minimum {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (f : X → Y) (he : stableCore f = robustLocus f)
    (hf : Finite (ConnectedComponents (robustLocus f)))
    (hne : Nonempty (ConnectedComponents (robustLocus f)))
    {K : Set Y} (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    CompactPresentationMinimum f K j := by
  obtain ⟨hr,hm,_⟩ := compact_presentation_comparison f he hf hne hc hk hj continuous_id Function.surjective_id
  refine ⟨hr,hm,⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,hr⟩,?_⟩,
    ⟨⟨_,inferInstance,id,continuous_id,Function.surjective_id,hm⟩,?_⟩⟩
  · rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (compact_presentation_comparison f he hf hne hc hk hj hq hs).2.2.1
  · rintro _ ⟨Q,inst,q,hq,hs,rfl⟩
    exact (compact_presentation_comparison f he hf hne hc hk hj hq hs).2.2.2

theorem compact_presentation_threshold {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} {K : Set Y} {j k : ℕ} {δ : ℝ}
    (hm : CompactPresentationMinimum f K j) (hδ : 0 ≤ δ) (h : W_R f K j ≤ δ ↔ k ≤ j) :
    CompactPresentationThreshold f K j δ k := by
  obtain ⟨_,_,hr,hs⟩ := hm
  rw [CompactPresentationThreshold,hr.csInf_eq,hs.csInf_eq,ENNReal.ofReal_le_ofReal_iff hδ]
  exact ⟨h,h⟩

theorem matrix_presentation_minimum (P : OddPosLeadPoly) {K : Set (HermitianMat 𝕜 n)}
    (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    CompactPresentationMinimum (matPoly P) K j :=
  compact_presentation_minimum (matPoly (𝕜 := 𝕜) (n := n) P) (stableCore_matPoly_eq_robustLocus P)
    (finite_connectedComponents_matPoly P) (nonempty_connectedComponents_matPoly P) hc hk hj

theorem block_presentation_minimum {ι : Type*} [Fintype ι] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    {K : Set (∀ i, HermitianMat 𝕜 (d i))}
    (hc : IsCompact K) (hk : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    CompactPresentationMinimum (blockMap 𝕜 d P) K j :=
  compact_presentation_minimum (blockMap 𝕜 d P) (blockMap_loci 𝕜 d P).1 (block_components_finite 𝕜 d P).1
    (block_components_finite 𝕜 d P).2 hc hk hj

/-- Equations (4) and (5) for the two presentation minima, including a single letter. -/
theorem matrix_presentation_curves (𝕜 : Type*) [RCLike 𝕜] (P : OddPosLeadPoly) (hn : 1 ≤ n)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let τ := tauBall P R δ hδ
    CompactPresentationThreshold f (Metric.closedBall 0 R) j δ (Nat.choose (n+τ-1) n) ∧
    CompactPresentationThreshold f (Metric.sphere 0 R) j δ (sphereThreshold n τ) := by
  intro f τ
  have hτ : 1 ≤ τ := tauBall_pos P hR hδ
  obtain ⟨b⟩ := block_witness_exists 𝕜 P hn hR hδ
  obtain ⟨w,hw⟩ := edgeWord_nonempty hn hτ
  have hne : (Metric.sphere (0 : HermitianMat 𝕜 n) R).Nonempty := ⟨_,b.boundary w hw⟩
  refine ⟨compact_presentation_threshold (matrix_presentation_minimum (𝕜 := 𝕜) (n := n) P (isCompact_closedBall 0 R)
    ⟨0,Metric.mem_closedBall_self hR.le⟩ hj) hδ (W_le_iff_ball P hR hδ hj),
    compact_presentation_threshold (matrix_presentation_minimum (𝕜 := 𝕜) (n := n) P (isCompact_sphere 0 R) hne hj) hδ ?_⟩
  by_cases h : τ ≤ 1
  · rw [sphereThreshold,ite_eq_left h]
    exact iff_of_true (W_le_sphere_of_tau_eq_one P hn hR hδ (le_antisymm h hτ) hj) hj
  · rw [sphereThreshold,ite_eq_right h]
    exact W_le_iff_sphere_of_two_le P hn hR hδ (show 2 ≤ τ by omega) hj

/-- Product ball and sphere thresholds over all input-preserving presentations. -/
theorem block_presentation_curves {ι : Type*} [Fintype ι] [Nonempty ι] (𝕜 : Type*) [RCLike 𝕜]
    (d : ι → ℕ) (P : ι → OddPosLeadPoly) (hd : ∀ i, 1 ≤ d i)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) {j : ℕ} (hj : 1 ≤ j) :
    let f := blockMap 𝕜 d P
    let τ := fun i => tauBall (P i) R δ hδ
    let k := ∏ i, Nat.choose (d i + τ i - 1) (d i)
    let kS := k - ∏ i, blockInteriorCount (d i) (τ i)
    CompactPresentationThreshold f (Metric.closedBall 0 R) j δ k ∧
    CompactPresentationThreshold f (Metric.sphere 0 R) j δ kS := by
  intro f τ k kS
  obtain ⟨hb,hs,_⟩ := block_native_curves 𝕜 d P hd hR hδ hj
  exact ⟨compact_presentation_threshold (block_presentation_minimum (𝕜 := 𝕜) d P (isCompact_closedBall 0 R)
    ⟨0,Metric.mem_closedBall_self hR.le⟩ hj) hδ hb,
    compact_presentation_threshold (block_presentation_minimum (𝕜 := 𝕜) d P (isCompact_sphere 0 R)
      (block_sphere_nonempty 𝕜 d P hd hR) hj) hδ hs⟩

/-- The zero parameter gives an attained extended minimum even when new
presentations without admissible menus are included. -/
theorem cubic_zero_extended_minimum {t : ℝ} (ht : 1 ≤ t)
    {K : Set (Schatten 𝕜 n ht)} (hc : IsCompact K) (hk : K.Nonempty)
    {j : ℕ} (hj : 1 ≤ j) :
    IsLeast (allPresentationValues 0 K j extendedR) 0 ∧
    IsLeast (allPresentationValues 0 K j extendedM) 0 := by
  have hf : Finite (ConnectedComponents
      (robustLocus (cubic (𝕜 := 𝕜) (n := n) ht 0))) := by
    have := cubic_zero_components 𝕜 n ht
    infer_instance
  have hm := compact_presentation_minimum (cubic ht 0) (cubic_loci ht 0)
    hf (cubic_robust_nonempty ht 0) hc hk hj
  unfold CompactPresentationMinimum at hm
  rw [(cubic_zero_errors ht hc hk hj).1, ENNReal.ofReal_zero] at hm
  exact hm.2.2

/-- Strictly positive minimum for one fixed strategy in either rule.
The identity realizes zero whenever the strict inequality fails. -/
theorem cubic_extended_advantage {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    let N := outlierCap n (2*a^3) t
    (0 < sInf (allPresentationValues a K 1 extendedR) ↔ n < 2*N) ∧
    (0 < sInf (allPresentationValues a K 1 extendedM) ↔ n < 2*N) := by
  intro N
  obtain ⟨hr,hm⟩ := all_presentations ht ha hn hK hSK hKB (le_refl 1)
  obtain ⟨_,he,_⟩ := cubic_finite_optimization ht ha hn hK hSK hKB (le_refl 1)
  rw [hr.csInf_eq,hm.csInf_eq,← he,ENNReal.ofReal_pos]
  exact ⟨cubic_strict_advantage ht ha hn hK hSK hKB,cubic_strict_advantage ht ha hn hK hSK hKB⟩

end StructureCompetition.CubicMenus
