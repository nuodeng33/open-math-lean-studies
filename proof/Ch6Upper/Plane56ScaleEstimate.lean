module
public import Ch6Upper.Plane56AxisNormalize

@[expose] public section

/-! The loss of 53 powers under inverse scaling. Quantify both small
and large errors with one constant independent of the target. -/
namespace Ch6Upper.Plane56.Axis
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def pullbackCost : ℝ := 8 * large^53 * shiftCost

lemma pullbackCost_pos : 0 < pullbackCost :=
  mul_pos (mul_pos (by norm_num) (pow_pos large_pos _)) shiftCost_pos

theorem root_power53 {e : ℝ} (he : 0 ≤ e) :
    e^(53/2:ℝ) = e * (Real.sqrt e)^51 := by
  calc
    _ = (Real.sqrt e)^53 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast he]
      norm_num
    _ = _ := by rw [show (53:ℕ) = 2+51 by decide,pow_add,Real.sq_sqrt he]

theorem power_cost {u e J : ℝ} (he : 0 < e) (hu : e ≤ u)
    (h : e ≤ 8 * (u / (Real.sqrt u / large)^53 * shiftCost) * J) :
    pullbackCost⁻¹ * e^(53/2:ℝ) ≤ J := by
  have h0 : 0 < u := he.trans_le hu
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr h0
  have hl := large_pos
  have eq : (8 * (u / (Real.sqrt u / large)^53 * shiftCost) * J) * Real.sqrt u ^ 51 =
      pullbackCost * J := by
    unfold pullbackCost
    calc
      _ = 8 * large^53 * shiftCost * J * (u / Real.sqrt u ^ 2) := by
        field_simp
      _ = _ := by rw [Real.sq_sqrt h0.le,div_self h0.ne',mul_one]
  rw [inv_mul_le_iff₀ pullbackCost_pos,root_power53 he.le]
  calc
    e * Real.sqrt e ^ 51 ≤ e * Real.sqrt u ^ 51 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hu) _) he.le
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (pow_nonneg hs.le 51)).trans_eq eq

#print axioms root_power53
#print axioms power_cost
end
end Ch6Upper.Plane56.Axis
