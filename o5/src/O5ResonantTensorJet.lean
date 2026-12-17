module

public import MAISSelectionFaceTaylor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! A one-line-segment Taylor mechanism shared by all finite faces, and
the exact quartic-in-direction coefficient of a smooth outer loss. -/
open Filter Set
open scoped Topology
open MAIS.SelectionTaylorRemainder
namespace MAIS.O5ResonantTaylor
noncomputable section

section Remainder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem first_derivative_linear_error (f : E → F) (hf : ContDiff ℝ 3 f) :
    ∃ r > 0, ∃ K ≥ 0, ∀ z : E, ‖z‖ < r →
      ‖fderiv ℝ f z - fderiv ℝ f 0 - (fderiv ℝ (fderiv ℝ f) 0) z‖ ≤ K * ‖z‖^2 := by
  let g := fderiv ℝ f
  have hg : ContDiff ℝ 2 g := hf.fderiv_right (by norm_num)
  have hG : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨K,V,hV,hLip⟩ := (hG.contDiffAt (x := (0:E))).exists_lipschitzOnWith
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,K,K.coe_nonneg,fun z hz => ?_⟩
  let S := Metric.closedBall (0:E) ‖z‖
  let H := g - (fderiv ℝ g 0 : E → E →L[ℝ] F)
  have hHd (y : E) : HasFDerivAt H (fderiv ℝ g y - fderiv ℝ g 0) y :=
    ((hg.differentiable (by norm_num) y).hasFDerivAt).sub (fderiv ℝ g 0).hasFDerivAt
  have hY (y : E) (hy : y ∈ S) : ‖fderiv ℝ g y-fderiv ℝ g 0‖ ≤ (K:ℝ)*‖z‖ := by
    have hyn : ‖y‖ ≤ ‖z‖ := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hy
    have hyV : y ∈ V := hrV (by simpa [Metric.mem_ball,dist_eq_norm] using hyn.trans_lt hz)
    have h0V : (0:E) ∈ V := hrV (Metric.mem_ball_self hr)
    have h := (hLip.dist_le_mul y hyV 0 h0V).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hyn) K.coe_nonneg)
    simpa [dist_eq_norm] using h
  have hzS : z ∈ S := by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have h0S : (0:E) ∈ S := by simp [S,Metric.mem_closedBall]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := H) (C := (K:ℝ)*‖z‖) (fun y _ => (hHd y).differentiableAt)
    (fun y hy => by rw [(hHd y).fderiv]; exact hY y hy)
    (convex_closedBall _ _) h0S hzS
  change ‖g z - fderiv ℝ g 0 z - (g 0 - fderiv ℝ g 0 0)‖ ≤ (K:ℝ)*‖z‖*‖z-0‖ at h
  rw [map_zero,sub_zero,sub_zero,mul_assoc,←pow_two] at h
  simpa only [g,sub_right_comm] using h
end Remainder

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def quarticPullback (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F) (x : E) : ℝ :=
  ((fderiv ℝ (fderiv ℝ ℓ) 0) (quadratic B x)) (quadratic B x) / 2

theorem quarticPullback_hasFDerivAt (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F)
    (hsym : ∀ x y : F, (fderiv ℝ (fderiv ℝ ℓ) 0 x) y = (fderiv ℝ (fderiv ℝ ℓ) 0 y) x)
    (x : E) :
    HasFDerivAt (quarticPullback ℓ B)
      ((fderiv ℝ (fderiv ℝ ℓ) 0 (quadratic B x)).comp (B x+B.flip x)) x := by
  let H := fderiv ℝ (fderiv ℝ ℓ) (0:F)
  have hQ := hasFDerivAt_quadratic B x
  have h := (hasFDerivAt_quadratic H (quadratic B x)).comp x hQ
  have h' := h.const_mul (1/2:ℝ)
  have hfun : (fun z => (1/2:ℝ)*(quadratic H ∘ quadratic B) z) = quarticPullback ℓ B := by
    funext y
    dsimp [quarticPullback,quadratic,H,Function.comp_def]
    ring
  rw [hfun] at h'
  refine h'.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
  change (1/2:ℝ)*(H (quadratic B x) ((B x+B.flip x) v) +
    H ((B x+B.flip x) v) (quadratic B x)) = H (quadratic B x) ((B x+B.flip x) v)
  rw [← hsym]
  ring

end Pullback

#print axioms first_derivative_linear_error
#print axioms quarticPullback_hasFDerivAt
end
end MAIS.O5ResonantTaylor
