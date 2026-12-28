module
public import MatrixPolicies
public import StructureCompetition.Symmetric.RawThinNative
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Filter Topology MatrixPolynomial
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The original finite spectral cut cover gives dense robust outputs even after changing
the output coordinates and norm by any homeomorphism. -/
theorem matPoly_recode_dense {Y : Type*} [PseudoMetricSpace Y] (P : OddPosLeadPoly)
    (u : HermitianMat 𝕜 n ≃ₜ Y) :
    closure ((u ∘ matPoly P) '' robustLocus (u ∘ matPoly P)) =
    closure (range (u ∘ matPoly P)) := by
  let f := matPoly (𝕜 := 𝕜) (n := n) P
  obtain ⟨T, -, hcov⟩ := (exact_global_strategy_count (𝕜 := 𝕜) (n := n) P).1
  have hF := dense_of_component_cover f T ((subset_univ _).trans hcov)
  change closure ((u ∘ f) '' robustLocus (u ∘ f)) = closure (range (u ∘ f))
  simp only [RankOneAtom.robustLocus_post_homeomorph, Set.image_comp, Set.range_comp,
      ← u.image_closure, hF]

/-- The arbitrary-norm original theorem for BOTH actual upstairs policies, not merely for
the base family of component images. The test ball is the one in the source author's theorem,
transported to the normed codomain. All assumptions on the upstairs representation are original. -/
theorem flagship_actual_any_norm (N : RealNorm (hermitianSubmodule 𝕜 n)) (P : OddPosLeadPoly)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {r : ℝ} (hr : 0 < r) (ht : tauBall P r 0 le_rfl = P.tau) :
    let F := withHermitianNorm N ∘ matPoly (𝕜 := 𝕜) (n := n) P
    let K := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) r
    W_inf_R (F ∘ q) K = 0 ∧ W_inf_M (F ∘ q) K = 0 ∧
    ∀ j, 1 ≤ j → j < Nat.choose (n + P.tau - 1) n →
      0 < W_R (F ∘ q) K j ∧ 0 < W_M (F ∘ q) K j := by
  let e := (toHermitianSubmodule (𝕜 := 𝕜) (n := n)).toHomeomorph
  let u := e.trans (RankOneAtom.normHomeomorph N)
  let f := matPoly (𝕜 := 𝕜) (n := n) P
  let g := u ∘ f
  let K := u '' Metric.closedBall (0 : HermitianMat 𝕜 n) r
  have hc : Continuous g := u.continuous.comp (continuous_matPoly P)
  have hdG := matPoly_recode_dense P u
  have hrq := presentation_robust_dense e q hq
  obtain ⟨hW₁,hW₂⟩ := adaptive_component_errors g q hc hq.1 hq.2.1 hrq hdG K
  obtain ⟨hN₁,hN₂⟩ := upstairs_nonempty g q hc hq.1 hq.2.1 hrq hdG
  let _ := hN₁
  let _ := hN₂
  have heq : stableCore g = robustLocus g := by
    rw [RankOneAtom.stableCore_post_homeomorph u f,RankOneAtom.robustLocus_post_homeomorph u f]
    exact stableCore_matPoly_eq_robustLocus P
  let _ : Nonempty (ConnectedComponents (robustLocus g)) := by
    rw [RankOneAtom.robustLocus_post_homeomorph u f]
    exact nonempty_connectedComponents_matPoly P
  let _ : Nonempty (ConnectedComponents (stableCore g)) := by rw [heq]; infer_instance
  have hK : IsCompact K := (isCompact_closedBall (0 : HermitianMat 𝕜 n) r).image u.continuous
  have hKn : K.Nonempty := (show (Metric.closedBall (0 : HermitianMat 𝕜 n) r).Nonempty from
    ⟨0,Metric.mem_closedBall_self hr.le⟩).image _
  obtain ⟨hi,hj⟩ := RankOneAtom.menu_errors_of_range_eq (RankOneAtom.component_images_post_homeomorph u f) K
  obtain ⟨h0,hpos,-⟩ := flagship_main_theorem_any_norm P N hr ht
  have hTarget : W_inf_target g K = 0 := (W_inf_R_eq_target g K hdG).symm.trans (hi.trans h0)
  refine ⟨hW₁.trans hTarget,hW₂.trans hTarget,?_⟩
  intro j hj₁ hb
  have hbasePos : 0 < W_R g K j := (lt_of_lt_of_eq (hpos j hj₁ hb) (hj j).symm)
  rw [W_M_eq_W_R_of_stableCore_eq_robustLocus g heq hK hKn hj₁] at hbasePos
  exact ⟨hbasePos.trans_le (W_M_le_W_R_comp g hq.1 hq.2.1 hK hKn hj₁),
    hbasePos.trans_le (W_M_le_W_M_comp g hq.1 hq.2.1 hK hKn hj₁)⟩
end StructureCompetition.ChapterEight
