module

public import MAISSelectionRadial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

@[expose] public section

/-! Relative Taylor error for the centered-logit composition on a quadratic face. -/
open scoped Topology BigOperators
open Filter Metric MAIS.Decay

namespace MAIS.SelectionTaylorRemainder

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def quadratic (B : E →L[ℝ] E →L[ℝ] F) (x : E) : F := B x x

theorem hasFDerivAt_quadratic (B : E →L[ℝ] E →L[ℝ] F) (x : E) :
    HasFDerivAt (quadratic B) (B x + B.flip x) x := by
  have h := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro y
    rfl

theorem quadratic_derivative_bound (B : E →L[ℝ] E →L[ℝ] F) (x : E) :
    ‖B x + B.flip x‖ ≤ (‖B‖ + ‖B.flip‖) * ‖x‖ := by
  exact (norm_add_le _ _).trans ((add_le_add (B.le_opNorm x) (B.flip.le_opNorm x)).trans_eq
    (add_mul _ _ _).symm)

/-- The error in replacing the outer loss by its linearization factors the actual
output norm. This factor is essential when several leading logits cancel. -/
theorem exists_relative_remainder_bound (B : E →L[ℝ] E →L[ℝ] F) (ℓ : F → ℝ)
    (hℓ : ContDiff ℝ 2 ℓ) : ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ x : E, ‖quadratic B x‖ < r →
        ‖fderiv ℝ (ℓ ∘ quadratic B) x -
          fderiv ℝ ((fderiv ℝ ℓ 0) ∘ quadratic B) x‖ ≤ K * ‖x‖ * ‖quadratic B x‖ := by
  have hC : ContDiff ℝ 1 (fderiv ℝ ℓ) := hℓ.fderiv_right (by norm_num)
  obtain ⟨K, s, hs, hLip⟩ := (hC.contDiffAt (x := (0 : F))).exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let M := ‖B‖ + ‖B.flip‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg B) (norm_nonneg B.flip)
  refine ⟨r, (K : ℝ) * M, hr, mul_nonneg K.coe_nonneg hM, ?_⟩
  intro x hx
  have hxs : quadratic B x ∈ s := hrs (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hzs : (0 : F) ∈ s := hrs (Metric.mem_ball_self hr)
  have hOut : ‖fderiv ℝ ℓ (quadratic B x) - fderiv ℝ ℓ 0‖ ≤ (K : ℝ) * ‖quadratic B x‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul (quadratic B x) hxs 0 hzs
  have hQ := hasFDerivAt_quadratic B x
  have h₁ := ((hℓ.differentiable (by norm_num) (quadratic B x)).hasFDerivAt).comp x hQ
  have h₂ := (fderiv ℝ ℓ 0).hasFDerivAt.comp x hQ
  rw [h₁.fderiv, h₂.fderiv, ← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ ‖fderiv ℝ ℓ (quadratic B x) - fderiv ℝ ℓ 0‖ * ‖B x + B.flip x‖ :=
      (fderiv ℝ ℓ (quadratic B x) - fderiv ℝ ℓ 0).opNorm_comp_le _
    _ ≤ ((K : ℝ) * ‖quadratic B x‖) * (M * ‖x‖) :=
      mul_le_mul hOut (quadratic_derivative_bound B x) (norm_nonneg _)
        (mul_nonneg K.coe_nonneg (norm_nonneg _))
    _ = _ := by ring

variable {G : Type*} [Group G] [Fintype G]

/-- Mean cross-entropy is C² as a function of the full tensor of logits. -/
theorem contDiff_tableLoss : ContDiff ℝ 2 (fun z : G → G → G → ℝ =>
    tableMean fun a b => crossEntropy (z a b) (a*b)) := by
  have hCE (a b : G) : ContDiff ℝ 2 (fun z : G → G → G → ℝ => crossEntropy (z a b) (a*b)) := by
    unfold crossEntropy
    apply ContDiff.sub
    · apply ContDiff.log
      · fun_prop
      · intro z
        exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
    · fun_prop
  unfold tableMean
  fun_prop

#print axioms hasFDerivAt_quadratic
#print axioms exists_relative_remainder_bound
#print axioms contDiff_tableLoss

end
end MAIS.SelectionTaylorRemainder
