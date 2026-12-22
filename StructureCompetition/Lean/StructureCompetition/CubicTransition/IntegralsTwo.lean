module

public import StructureCompetition.CubicTransition.ProfilesConstants
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The second critical integral

Set x=u^(3/2)/(u^(3/2)+(1-u)^(3/2)). The Jacobian cancels the
denominator in I₂, leaving the area of a semicircle after a linear
change of variable. All substitutions include their endpoints.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Set MeasureTheory Real Spacing

private noncomputable def sumThreeHalves (u : ℝ) :=
  u ^ (3/2:ℝ) + (1-u) ^ (3/2:ℝ)

private noncomputable def ratioThreeHalves (u : ℝ) := u ^ (3/2:ℝ) / sumThreeHalves u

variable {u : ℝ}

private lemma sumThreeHalves_pos (hu : u ∈ Icc (0:ℝ) 1) : 0 < sumThreeHalves u := by
  unfold sumThreeHalves
  rcases hu.1.eq_or_lt with h|h
  · rw [← h,sub_zero,Real.one_rpow]
    positivity
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _)
    (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)

private lemma ratioThreeHalves_mem (hu : u ∈ Icc (0:ℝ) 1) :
    ratioThreeHalves u ∈ Icc (0:ℝ) 1 := by
  have hp := sumThreeHalves_pos hu
  exact ⟨div_nonneg (Real.rpow_nonneg hu.1 _) hp.le, (div_le_one hp).mpr
    (le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))⟩

private lemma threeHalves_mul_sqrt (hu : 0 ≤ u) : u ^ (3/2:ℝ) = u * √u := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.sqrt_eq_rpow,
    Real.rpow_add_of_nonneg hu zero_le_one (by norm_num), Real.rpow_one]

private lemma ratioThreeHalves_deriv (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt ratioThreeHalves ((3/2) * √(u*(1-u)) / sumThreeHalves u ^ 2) u := by
  have hp := sumThreeHalves_pos hu
  have h1 := (hasDerivAt_id' u).rpow_const (p := 3/2) (.inr (by norm_num))
  have h2 := ((hasDerivAt_id' u).const_sub 1).rpow_const (p := 3/2) (.inr (by norm_num))
  have h := h1.div (h1.add h2) hp.ne'
  have he : ((1*(3/2:ℝ)*u ^ (3/2-1:ℝ)) * sumThreeHalves u - u ^ (3/2:ℝ) *
      (1*(3/2:ℝ)*u ^ (3/2-1:ℝ) + -1*(3/2:ℝ)*(1-u) ^ (3/2-1:ℝ))) =
      (3/2) * √(u*(1-u)) := by
    unfold sumThreeHalves
    rw [show (3/2-1:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      threeHalves_mul_sqrt hu.1, threeHalves_mul_sqrt (sub_nonneg.mpr hu.2), Real.sqrt_mul hu.1]
    ring
  rw [← he]
  exact h

private lemma criticalM_two_ratio (hu : u ∈ Icc (0:ℝ) 1) :
    (criticalM 2 (ratioThreeHalves u) ^ (2+1:ℝ))⁻¹ = sumThreeHalves u ^ 2 := by
  have hp := sumThreeHalves_pos hu
  have hy := sub_nonneg.mpr hu.2
  have he : 1 - ratioThreeHalves u = (1-u) ^ (3/2:ℝ) / sumThreeHalves u := by
    rw [ratioThreeHalves, sub_eq_iff_eq_add, ← add_div, add_comm]
    exact (div_self hp.ne').symm
  have hm : criticalM 2 (ratioThreeHalves u) = 1/(sumThreeHalves u ^ (2/3:ℝ)) := by
    rw [criticalM, he, ratioThreeHalves, show criticalR 2 = 2/3 by norm_num [criticalR],
      Real.div_rpow (Real.rpow_nonneg hu.1 _) hp.le,
      Real.div_rpow (Real.rpow_nonneg hy _) hp.le, ← Real.rpow_mul hu.1, ← Real.rpow_mul hy,
      show (3/2:ℝ)*(2/3) = 1 by norm_num, Real.rpow_one, Real.rpow_one, ← add_div, add_sub_cancel]
  rw [hm, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
    ← Real.rpow_mul hp.le, show (2/3:ℝ)*(2+1) = 2 by norm_num, Real.rpow_two, one_div, inv_inv]

/-- Semicircle area in unit-interval coordinates. -/
theorem integral_sqrt_unit_product : (∫ u in (0:ℝ)..1, √(u*(1-u))) = π/8 := by
  have h := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x => √(1-x^2)) (by norm_num : (2:ℝ) ≠ 0) 1
  rw [show (2:ℝ)*0-1 = -1 by norm_num, show (2:ℝ)*1-1 = 1 by norm_num,
    integral_sqrt_one_sub_sq, smul_eq_mul] at h
  have he : (∫ x in (0:ℝ)..1, √(1-(2*x-1)^2)) = 2 * ∫ x in (0:ℝ)..1, √(x*(1-x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show 1-(2*x-1)^2 = 2^2*(x*(1-x)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem criticalI_two : criticalI 2 = 3*π/16 := by
  let g : ℝ → ℝ := fun x => (criticalM 2 x ^ (2+1:ℝ))⁻¹
  let f' := fun u => (3/2) * √(u*(1-u)) / sumThreeHalves u ^ 2
  have hg : ContinuousOn g (ratioThreeHalves '' uIcc 0 1) := by
    apply (criticalM_pow_positive (t := 2) (by norm_num)).reciprocal.mono
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨u,hu,rfl⟩
    exact ratioThreeHalves_mem hu
  have hd : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt ratioThreeHalves (f' u) u := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ h => ratioThreeHalves_deriv h
  have hv : ContinuousOn f' (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hsum : Continuous sumThreeHalves := by unfold sumThreeHalves; fun_prop
    exact ContinuousOn.div (by fun_prop) (hsum.pow 2).continuousOn
      (fun u hu => (pow_pos (sumThreeHalves_pos hu) 2).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv' hd hv hg
  have h0 : ratioThreeHalves 0 = 0 := by
    simp [ratioThreeHalves,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  have h1 : ratioThreeHalves 1 = 1 := by
    simp [ratioThreeHalves,sumThreeHalves,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  rw [h0,h1] at hsub
  change (∫ x in (0:ℝ)..1, g x) = _
  rw [← hsub]
  calc
    _ = (∫ u in (0:ℝ)..1, (3/2) * √(u*(1-u))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      dsimp only [g,f',Function.comp_apply]
      rw [criticalM_two_ratio hu, mul_div_cancel₀ _ (pow_pos (sumThreeHalves_pos hu) 2).ne']
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_sqrt_unit_product]; ring

end StructureCompetition.CubicTransition
