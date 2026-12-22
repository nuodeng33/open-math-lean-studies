module

public import StructureCompetition.CubicTransition.ProfilesFixed
public import StructureCompetition.CubicTransition.Allocation

/-!
# Comparing the divided fixed height with the critical density

A tangent at one bounds every feasible split. This avoids having to
extract limits of minimizing splits as the fold approaches one.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Set Spacing

variable {t ζ x h s : ℝ}

lemma fixed_term_divided (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : 0 < s) :
    fixedTerm t ζ (fixedCap t ζ * h) s =
      (ζ + (1-ζ) * (h^(1/t) * s^(-(1/t))))^t := by
  have ht' : 0 < t := by linarith
  have hp := sub_pos.mpr hζ.2
  rw [fixedTerm, fixedCap, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow hh hs.le, Real.rpow_neg hs.le, ← Real.rpow_mul hp.le,
    mul_one_div_cancel ht'.ne', Real.rpow_one, div_eq_mul_inv (h^(1/t))]

lemma fixed_weight_threshold (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h) :
    (criticalM t x ^ (1+1/t) * h^(1/t) ≤ 1 ↔ h ≤ (criticalM t x ^ (t+1))⁻¹) ∧
    (criticalM t x ^ (1+1/t) * h^(1/t) < 1 ↔ h < (criticalM t x ^ (t+1))⁻¹) := by
  have ht' : 0 < t := by linarith
  have hm := criticalM_pos ht hx
  have hp := Real.rpow_pos_of_pos hm (t+1)
  have h₀ : 0 ≤ criticalM t x ^ (1+1/t) * h^(1/t) := by positivity
  have he : (criticalM t x ^ (1+1/t) * h^(1/t))^t = criticalM t x ^ (t+1) * h := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm.le, ← Real.rpow_mul hh,
      add_mul, one_mul, one_div_mul_cancel ht'.ne', Real.rpow_one]
  rw [← Real.rpow_le_rpow_iff h₀ zero_le_one ht', ← Real.rpow_lt_rpow_iff h₀ zero_le_one ht',
    he, Real.one_rpow, ← one_div (criticalM t x ^ (t+1)), le_div_iff₀' hp, lt_div_iff₀' hp]
  exact ⟨Iff.rfl,Iff.rfl⟩

private lemma fixed_term_tangent (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hh : 0 ≤ h) (hs : 0 < s) :
    1 + t * ((ζ + (1-ζ) * (h^(1/t) * s^(-(1/t)))) - 1) ≤
      fixedTerm t ζ (fixedCap t ζ * h) s := by
  have hp := sub_pos.mpr hζ.2
  have hj : 0 ≤ ζ + (1-ζ) * (h^(1/t) * s^(-(1/t))) := add_nonneg hζ.1 (by positivity)
  rw [fixed_term_divided ht hζ hh hs]
  simpa only [add_sub_cancel] using
    one_add_mul_self_le_rpow_one_add (show -1 ≤ ζ + (1-ζ) * (h^(1/t) * s^(-(1/t))) - 1
      by linarith) ht

/-- A finite-ζ bound, valid at both spectral walls as well. -/
theorem fixedH_divided_upper (ht : 1 ≤ t) (hζ : ζ ∈ Ico (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    fixedH t ζ x / fixedCap t ζ ≤ (criticalM t x ^ (t+1))⁻¹ := by
  have hcap := fixedCap_pos t hζ
  apply (div_le_iff₀ hcap).mpr
  apply csSup_le ⟨_, fixed_half_feasible ht hζ hx⟩
  rintro a ⟨ha, s, hs, hF⟩
  let h := a / fixedCap t ζ
  have hh := div_nonneg ha hcap.le
  have he : fixedCap t ζ * h = a := mul_div_cancel₀ _ hcap.ne'
  have h₁ := mul_le_mul_of_nonneg_left (fixed_term_tangent ht hζ hh hs.1) hx.1
  have h₂ := mul_le_mul_of_nonneg_left (fixed_term_tangent ht hζ hh (sub_pos.mpr hs.2))
    (sub_nonneg.mpr hx.2)
  have ht' : 0 < t := by linarith
  have hp := mul_pos ht' (sub_pos.mpr hζ.2)
  have hsum := add_le_add h₁ h₂
  rw [he] at hsum
  have hB : (x*s^(-(1/t)) + (1-x)*(1-s)^(-(1/t))) * h^(1/t) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold h
    unfold fixedObjective at hF
    linarith only [hsum,hF]
  have hl := critical_weight_lower ht hx.1 (sub_nonneg.mpr hx.2) hs.1 (sub_pos.mpr hs.2)
  rw [add_sub_cancel, Real.one_rpow, mul_one] at hl
  have hle := (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hh (1/t))).trans hB
  exact (div_le_iff₀ hcap).mp ((fixed_weight_threshold ht hx hh).1.mp hle)

end StructureCompetition.CubicTransition
