module

public import StructureCompetition.MatrixPolynomial.CriticalEndpoint
public import StructureCompetition.MatrixPolynomial.BlockComposition

/-! The actual operator-norm errors on positive-radius balls and spheres
belong to finite lists determined entirely by scalar endpoints. -/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

variable {𝕜 : Type*} [RCLike 𝕜] {n j : ℕ} {R : ℝ}

private lemma robust_error_nonneg {X : Type*} [PseudoMetricSpace X] (f : X → X)
    (K : Set X) (j : ℕ) : 0 ≤ W_R f K j := by
  apply Real.sInf_nonneg
  rintro _ ⟨T,hT,_,rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨x,_,rfl⟩
  exact menuPointErr_nonneg _ _ _ _

/-- A finite candidate test for the numerical error, valid for any
threshold depending only on the scalar cover count. -/
theorem critical_error_least (P : OddPosLeadPoly) (hR : 0 < R)
    (A : ℕ → Prop) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ δ : ℝ, ∀ hδ : 0 ≤ δ, E ≤ δ ↔ A (tauBall P R δ hδ)) :
    IsLeast {δ : ℝ | δ ∈ criticalTolerances P R ∧ ∃ hδ : 0 ≤ δ, A (tauBall P R δ hδ)} E := by
  obtain ⟨t,ht,hc,het,-⟩ := critical_reduction_ball P hR he
  have ha := (h E he).mp le_rfl
  have het' : E ≤ t := (h t ht).mpr (het.symm ▸ ha)
  refine ⟨⟨(le_antisymm hc.1.2 het') ▸ hc.1.1,he,ha⟩,?_⟩
  rintro δ ⟨-,hδ,ha⟩
  exact (h δ hδ).mpr ha

/-- On a ball the least successful scalar candidate is the actual W_j. -/
theorem critical_ball_error (P : OddPosLeadPoly) (hR : 0 < R) (hj : 1 ≤ j) :
    IsLeast {δ : ℝ | δ ∈ criticalTolerances P R ∧ ∃ hδ : 0 ≤ δ,
      Nat.choose (n + tauBall P R δ hδ - 1) n ≤ j}
      (W_R (matPoly (𝕜 := 𝕜) (n := n) P) (Metric.closedBall 0 R) j) :=
  critical_error_least P hR (fun k => Nat.choose (n + k - 1) n ≤ j)
    (robust_error_nonneg _ _ _) (fun _ hδ => W_le_iff_ball P hR hδ hj)

/-- The endpoint count on a sphere includes the single-letter case. -/
noncomputable def sphereThreshold (n k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else Nat.choose (n+k-1) n - Nat.choose (n+k-3) n

theorem critical_sphere_error (P : OddPosLeadPoly) (hn : 1 ≤ n) (hR : 0 < R) (hj : 1 ≤ j) :
    IsLeast {δ : ℝ | δ ∈ criticalTolerances P R ∧ ∃ hδ : 0 ≤ δ,
      sphereThreshold n (tauBall P R δ hδ) ≤ j}
      (W_R (matPoly (𝕜 := 𝕜) (n := n) P) (Metric.sphere 0 R) j) := by
  refine critical_error_least P hR (fun k => sphereThreshold n k ≤ j)
    (robust_error_nonneg _ _ _) ?_
  intro δ hδ
  by_cases h : tauBall P R δ hδ ≤ 1
  · rw [sphereThreshold, ite_eq_left h]
    exact iff_of_true (W_le_sphere_of_tau_eq_one P hn hR hδ
      (le_antisymm h (tauBall_pos P hR hδ)) hj) hj
  · rw [sphereThreshold, ite_eq_right h]
    exact W_le_iff_sphere_of_two_le P hn hR hδ (by omega) hj

/-- The same candidate set works for both policies. -/
theorem critical_native_errors (P : OddPosLeadPoly) (hn : 1 ≤ n) (hR : 0 < R) (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let C := criticalTolerances P R
    W_R f (Metric.closedBall 0 R) j ∈ C ∧ W_R f (Metric.sphere 0 R) j ∈ C ∧
    W_M f (Metric.closedBall 0 R) j ∈ C ∧ W_M f (Metric.sphere 0 R) j ∈ C := by
  intro f C
  have h (K) : W_M f K j = W_R f K j := by
    have hs (c : ConnectedComponents (robustLocus f)) :
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) = componentSet f c := by
      ext x
      exact ⟨by rintro ⟨⟨y,hy⟩,hc,rfl⟩; exact ⟨hy,hc⟩,
        by rintro ⟨hx,hc⟩; exact ⟨⟨x,hx⟩,hc,rfl⟩⟩
    change locusMenu f K j (stableCore f) = W_R f K j
    rw [show stableCore f = robustLocus f from stableCore_matPoly_eq_robustLocus P]
    simp only [locusMenu,hs,W_R]
  rw [h,h]
  have hb := (critical_ball_error (𝕜 := 𝕜) (n := n) P hR hj).1.1
  have hs := (critical_sphere_error (𝕜 := 𝕜) P hn hR hj).1.1
  exact ⟨hb,hs,hb,hs⟩

/-- Sorting or comparing only scalar endpoints suffices to recover both
numerical errors. Each minimum is attained in the same finite list. -/
theorem critical_endpoint_formulas (P : OddPosLeadPoly) (hn : 1 ≤ n) (hR : 0 < R)
    (hj : 1 ≤ j) :
    let f := matPoly (𝕜 := 𝕜) (n := n) P
    let m := fun (δ : ℝ) (hδ : 0 ≤ δ) =>
      endpointCoverCount (enlargedRanges P δ hδ) (↑(-R)) (↑R)
    IsLeast {δ : ℝ | δ ∈ criticalTolerances P R ∧ ∃ hδ : 0 ≤ δ,
      Nat.choose (n + m δ hδ - 1) n ≤ j} (W_R f (Metric.closedBall 0 R) j) ∧
    IsLeast {δ : ℝ | δ ∈ criticalTolerances P R ∧ ∃ hδ : 0 ≤ δ,
      sphereThreshold n (m δ hδ) ≤ j} (W_R f (Metric.sphere 0 R) j) := by
  dsimp only
  simp only [← tauBall_endpointCoverCount P hR]
  exact ⟨critical_ball_error P hR hj,critical_sphere_error P hn hR hj⟩

section Blocks

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- The union of the per-block candidates is finite. -/
theorem finite_block_candidates (P : ι → OddPosLeadPoly) (R : ℝ) :
    (⋃ i, criticalTolerances (P i) R).Finite :=
  Set.finite_iUnion fun i => finite_criticalTolerances (P i) R

/-- Rounding to the last member of the union of all scalar candidate
sets preserves every block's count simultaneously. -/
theorem critical_reduction_blocks (P : ι → OddPosLeadPoly) (hR : 0 < R)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t,
      IsGreatest ((⋃ i, criticalTolerances (P i) R) ∩ Set.Iic δ) t ∧
      ∀ i, tauBall (P i) R t ht = tauBall (P i) R δ hδ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz : 0 ∈ ⋃ i, criticalTolerances (P i) R :=
    Set.mem_iUnion.mpr ⟨i,zero_mem_criticalTolerances _ _⟩
  obtain ⟨t,ht,hc⟩ := exists_critical_floor (finite_block_candidates P R) hz hδ
  refine ⟨t,ht,hc,fun k => ?_⟩
  obtain ⟨s,hs,hk,he,-⟩ := critical_reduction_ball (P k) hR hδ
  have hm : s ≤ t := hc.2 ⟨Set.mem_iUnion.mpr ⟨k,hk.1.1⟩,hk.1.2⟩
  have hi : IsGreatest (criticalTolerances (P k) R ∩ Set.Iic t) s :=
    ⟨⟨hk.1.1,hm⟩,fun _ ha => hk.2 ⟨ha.1,le_trans ha.2 hc.1.2⟩⟩
  exact (critical_count_ball hR hs ht hi).symm.trans he

/-- No additional tolerances are introduced by the maximum metric,
including the sphere's subtraction of interior-only words. -/
theorem critical_block_errors (𝕜 : Type*) [RCLike 𝕜] (d : ι → ℕ) (P : ι → OddPosLeadPoly)
    (hd : ∀ i, 1 ≤ d i) (hR : 0 < R) (hj : 1 ≤ j) :
    let f := blockMap 𝕜 d P
    let C := ⋃ i, criticalTolerances (P i) R
    W_R f (Metric.closedBall 0 R) j ∈ C ∧ W_R f (Metric.sphere 0 R) j ∈ C ∧
    W_M f (Metric.closedBall 0 R) j ∈ C ∧ W_M f (Metric.sphere 0 R) j ∈ C := by
  intro f C
  have aux {E : ℝ} (he : 0 ≤ E) (A : (ι → ℕ) → Prop)
      (h : ∀ δ : ℝ, ∀ hδ : 0 ≤ δ, E ≤ δ ↔ A (fun i => tauBall (P i) R δ hδ)) :
      E ∈ C := by
    obtain ⟨t,ht,hc,hk⟩ := critical_reduction_blocks P hR he
    have ht' : E ≤ t := (h t ht).mpr ((funext hk).symm ▸ (h E he).mp le_rfl)
    exact (le_antisymm hc.1.2 ht') ▸ hc.1.1
  let B := fun k : ι → ℕ => ∏ i, Nat.choose (d i + k i - 1) (d i)
  let S := fun k : ι → ℕ => B k - ∏ i, blockInteriorCount (d i) (k i)
  have hb : W_R f (Metric.closedBall 0 R) j ∈ C :=
    aux (robust_error_nonneg _ _ _) (fun k => B k ≤ j)
      (fun _ hδ => (block_native_curves 𝕜 d P hd hR hδ hj).1)
  have hs : W_R f (Metric.sphere 0 R) j ∈ C :=
    aux (robust_error_nonneg _ _ _) (fun k => S k ≤ j)
      (fun _ hδ => (block_native_curves 𝕜 d P hd hR hδ hj).2.1)
  dsimp only [f]
  rw [block_menu_policy,block_menu_policy]
  exact ⟨hb,hs,hb,hs⟩

end Blocks

end StructureCompetition.MatrixPolynomial
