module

public import O5ResonantTensorJet

@[expose] public section

/-! Uniform fifth-order error for the gradient of the physical frozen
bilinear-logit pullback. After dividing by the radius this is the
required order-r⁴ remainder in the angular equation. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.SelectionTaylorRemainder MAIS.SelectionFaceTaylor MAIS.Decay

namespace MAIS.O5ResonantTaylor
noncomputable section

theorem tableLoss_contDiff_three {G : Type*} [Group G] [Fintype G] :
    ContDiff ℝ 3 (tableLoss : Tensor G → ℝ) := by
  have hCE (a b : G) : ContDiff ℝ 3 (fun z : G → G → G → ℝ => crossEntropy (z a b) (a*b)) := by
    unfold crossEntropy
    apply ContDiff.sub
    · apply ContDiff.log
      · fun_prop
      · intro z
        exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
    · fun_prop
  unfold tableLoss tableMean
  fun_prop

section Frozen
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quadratic_smul_exact (B : E →L[ℝ] E →L[ℝ] F) (a : ℝ) (x : E) :
    quadratic B (a • x) = a^2 • quadratic B x := by
  simp [quadratic,map_smul,smul_smul,pow_two]

theorem quadratic_pullback_gradient_jet (ℓ : F → ℝ) (B : E →L[ℝ] E →L[ℝ] F)
    (hℓ : ContDiff ℝ 3 ℓ) :
    ∃ r > 0, ∃ K ≥ 0, ∀ (a : ℝ) (x : E), ‖quadratic B (a • x)‖ < r →
       ‖fderiv ℝ (ℓ ∘ quadratic B) (a • x) -
           a • fderiv ℝ ((fderiv ℝ ℓ 0) ∘ quadratic B) x -
           a^3 • fderiv ℝ (quarticPullback ℓ B) x‖ ≤ K * |a|^5 * ‖x‖^5 := by
  obtain ⟨r,hr,K,hK,hJet⟩ := first_derivative_linear_error ℓ hℓ
  let M := ‖B‖ + ‖B.flip‖
  refine ⟨r,hr,K*‖B‖^2*M,by dsimp [M]; positivity,?_⟩
  intro a x hSmall
  let y := a • x
  let Q := quadratic B
  let H := fderiv ℝ (fderiv ℝ ℓ) (0:F)
  have hSymm : ∀ u v : F, H u v = H v u :=
    (hℓ.contDiffAt (x := (0:F))).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_num)
  let D := fderiv ℝ ℓ (Q y) - fderiv ℝ ℓ 0 - H (Q y)
  have hE : ‖D‖ ≤ K*‖Q y‖^2 := hJet _ hSmall
  have hQ (z : E) := hasFDerivAt_quadratic B z
  have hℓy := ((((hℓ.differentiable (by norm_num)) (Q y)).hasFDerivAt).comp y (hQ y)).fderiv
  have hℓ0 := ((fderiv ℝ ℓ 0).hasFDerivAt.comp x (hQ x)).fderiv
  have hP := (quarticPullback_hasFDerivAt ℓ B hSymm x).fderiv
  have hBy : B y + B.flip y = a • (B x+B.flip x) := by
    simp [y,map_smul,smul_add]
  have hHy : H (Q y) = a^2 • H (Q x) := by
    dsimp [Q,y]
    rw [quadratic_smul_exact,map_smul]
  have hId : fderiv ℝ (ℓ ∘ Q) y - a • fderiv ℝ ((fderiv ℝ ℓ 0) ∘ Q) x -
      a^3 • fderiv ℝ (quarticPullback ℓ B) x =
      D.comp (B y+B.flip y) := by
    rw [hℓy,hℓ0,hP]
    unfold D
    ext w
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      hHy,hBy,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
    ring
  change ‖fderiv ℝ (ℓ ∘ Q) y - a • fderiv ℝ ((fderiv ℝ ℓ 0) ∘ Q) x -
      a^3 • fderiv ℝ (quarticPullback ℓ B) x‖ ≤ _
  rw [hId]
  have hQb : ‖Q y‖ ≤ ‖B‖*‖y‖^2 := by
    change ‖B y y‖ ≤ _
    calc
      _ ≤ ‖B y‖*‖y‖ := (B y).le_opNorm _
      _ ≤ (‖B‖*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ‖D‖*‖B y+B.flip y‖ := D.opNorm_comp_le _
    _ ≤ (K*‖Q y‖^2)*(M*‖y‖) :=
      mul_le_mul hE (quadratic_derivative_bound B y) (norm_nonneg _) (by positivity)
    _ ≤ (K*(‖B‖*‖y‖^2)^2)*(M*‖y‖) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hQb 2) hK) (by dsimp [M]; positivity)
    _ = _ := by
      simp only [y,norm_smul,Real.norm_eq_abs]
      ring
end Frozen

#print axioms quadratic_pullback_gradient_jet
end
end MAIS.O5ResonantTaylor
