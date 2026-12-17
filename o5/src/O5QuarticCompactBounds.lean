module

public import O5ReluQuarticPathJet

@[expose] public section

/-! Compact unit-ball bounds for the exact quartic and its Euclidean
gradient. These constants can be taken uniformly over all true faces. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.SelectionTaylorRemainder

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
theorem quarticPullback_contDiff (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F) :
    ContDiff ℝ 2 (quarticPullback ℓ B) := by
  let H := fderiv ℝ (fderiv ℝ ℓ) (0:F)
  have hQ : ContDiff ℝ 2 (quadratic B) := by
    unfold quadratic
    fun_prop
  have hHQ : ContDiff ℝ 2 (fun x => H (quadratic B x)) := H.contDiff.comp hQ
  change ContDiff ℝ 2 (fun x => (H (quadratic B x)) (quadratic B x) / 2)
  fun_prop

theorem quartic_compact_value_grad_bounds (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F) :
    let P := quarticPullback ℓ B
    ∃ C ≥ 0, ∃ L ≥ 0,
      (∀ x, ‖x‖ ≤ 1 → ‖gradient P x‖ ≤ C) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        |P y-P x| ≤ C*‖y-x‖ ∧ ‖gradient P y-gradient P x‖ ≤ L*‖y-x‖) := by
  dsimp only
  let P := quarticPullback ℓ B
  let S := Metric.closedBall (0:E) 1
  have hC : IsCompact S := isCompact_closedBall _ _
  have hP : ContDiff ℝ 2 P := quarticPullback_contDiff ℓ B
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have hGrad : ContDiff ℝ 1 (gradient P) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hDP
  have hDg : Continuous (fderiv ℝ (gradient P)) := hGrad.continuous_fderiv (by norm_num)
  obtain ⟨C,hC₀⟩ := hC.bddAbove_image hDP.continuous.norm.continuousOn
  obtain ⟨L,hL₀⟩ := hC.bddAbove_image hDg.norm.continuousOn
  have hB (x : E) (hx : x ∈ S) : ‖fderiv ℝ P x‖ ≤ max C 0 :=
    (hC₀ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hBg (x : E) (hx : x ∈ S) : ‖fderiv ℝ (gradient P) x‖ ≤ max L 0 :=
    (hL₀ ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have hm (x : E) (hx : ‖x‖ ≤ 1) : x ∈ S := by
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using hx
  refine ⟨max C 0,le_max_right _ _,max L 0,le_max_right _ _,?_,?_⟩
  · intro x hx
    change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ P x)‖ ≤ max C 0
    rw [LinearIsometryEquiv.norm_map]
    exact hB x (hm x hx)
  · intro x y hx hy
    refine ⟨?_,?_⟩
    · rw [← Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hP.differentiable (by norm_num) z) hB (convex_closedBall _ _) (hm _ hx) (hm _ hy)
    · exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hGrad.differentiable (by norm_num) z) hBg (convex_closedBall _ _) (hm _ hx) (hm _ hy)

#print axioms quartic_compact_value_grad_bounds
end
end MAIS.O5ResonantTaylor
