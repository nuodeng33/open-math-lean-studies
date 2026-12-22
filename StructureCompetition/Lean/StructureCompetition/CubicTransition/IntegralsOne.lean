module

public import StructureCompetition.CubicTransition.ProfilesConstants
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The first critical integral

The change x=(1-cos θ)/2 sends [0,π] to [0,1]. The transformed
integrand has a primitive regular at both ends of the angular range.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Set MeasureTheory Real Spacing

lemma criticalM_one (x : ℝ) : criticalM 1 x = √x + √(1-x) := by
  simp only [criticalM,criticalR,Real.sqrt_eq_rpow,one_add_one_eq_two]

private noncomputable def halfCos (θ : ℝ) := (1 - cos θ) / 2

private lemma halfCos_mem (θ : ℝ) : halfCos θ ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold halfCos; linarith [cos_le_one θ], by unfold halfCos; linarith [neg_one_le_cos θ]⟩

private lemma criticalM_one_halfCos {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    criticalM 1 (halfCos θ) ^ (1+1:ℝ) = 1+sin θ := by
  obtain ⟨hx,hy⟩ := halfCos_mem θ
  have hs : √(halfCos θ * (1-halfCos θ)) = sin θ / 2 := by
    apply (sqrt_eq_iff_eq_sq (mul_nonneg hx (sub_nonneg.mpr hy))
      (div_nonneg (sin_nonneg_of_mem_Icc hθ) (by norm_num))).mpr
    unfold halfCos
    nlinarith [sin_sq_add_cos_sq θ]
  rw [one_add_one_eq_two, Real.rpow_two, criticalM_one, add_sq, Real.sq_sqrt hx,
    Real.sq_sqrt (sub_nonneg.mpr hy), mul_assoc, ← Real.sqrt_mul hx, hs]
  ring

private noncomputable def anglePrimitive (θ : ℝ) := (θ + cos θ / (1+sin θ))/2

private lemma anglePrimitive_deriv {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    HasDerivAt anglePrimitive ((1+sin θ)⁻¹ * (sin θ/2)) θ := by
  have hp : 0 < 1 + sin θ := by linarith [sin_nonneg_of_mem_Icc hθ]
  have h := ((hasDerivAt_id' θ).add
    ((hasDerivAt_cos θ).div ((hasDerivAt_sin θ).const_add 1) hp.ne')).div_const 2
  rw [show (1 + (-sin θ * (1 + sin θ) - cos θ * cos θ) / (1 + sin θ) ^ 2) / 2 =
    (1+sin θ)⁻¹ * (sin θ/2) by
      field_simp
      nlinarith [sin_sq_add_cos_sq θ]] at h
  exact h

/-- I₁ is the same constant as in the signed rank-one problem. -/
theorem criticalI_one : criticalI 1 = π/2 - 1 := by
  let g : ℝ → ℝ := fun x => (criticalM 1 x ^ (1+1:ℝ))⁻¹
  have hg : ContinuousOn g (halfCos '' uIcc 0 π) :=
    (criticalM_pow_positive (t := 1) le_rfl).reciprocal.mono (by
      rintro _ ⟨θ,_,rfl⟩
      exact halfCos_mem θ)
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt halfCos (sin θ / 2) θ := by
    intro θ _
    have h := ((hasDerivAt_cos θ).const_sub 1).div_const 2
    rw [neg_neg] at h
    exact h
  have hv : ContinuousOn (fun θ => sin θ / 2) (uIcc 0 π) := by fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv' hd hv hg
  have hderiv : ∀ θ ∈ uIcc 0 π,
      HasDerivAt anglePrimitive ((g ∘ halfCos) θ * (sin θ/2)) θ := by
    intro θ hθ
    rw [uIcc_of_le pi_pos.le] at hθ
    dsimp only [g,Function.comp_apply]
    rw [criticalM_one_halfCos hθ]
    exact anglePrimitive_deriv hθ
  have hint := (hg.comp (show ContinuousOn halfCos (uIcc 0 π) from
    fun θ h => (hd θ h).continuousAt.continuousWithinAt) (mapsTo_image _ _)).mul hv
  change (∫ x in (0:ℝ)..1, g x) = _
  have h0 : halfCos 0 = 0 := by simp [halfCos]
  have h1 : halfCos π = 1 := by norm_num [halfCos]
  rw [h0,h1] at hsub
  rw [← hsub,intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint.intervalIntegrable]
  simp [anglePrimitive]
  ring

end StructureCompetition.CubicTransition
