module
public import Ch6Upper.Plane56LowerCompare
public import Ch6Upper.Plane56AxisBoundary
public import Ch6Upper.Plane56UpperCompare
public import Ch6Upper.Plane56Conditional
public import Ch6Upper.Plane56FullDensity

@[expose] public section

/-! The full comparison and the conditional transfer to a gap at
seven products. All three quantities use the original coefficient sets. -/
namespace Ch6Upper.Plane56.ThinError
open Ch6Upper.Plane56.Axis Ch6Upper.Plane56.Dominant
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

theorem comparison_with_entire_image :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      c * allError^(53/2:ℝ) ≤ jointValue ∧ jointValue ≤ C * allError := by
  obtain ⟨C,hC,hu⟩ := upper_estimate
  exact ⟨pullbackCost⁻¹,C,inv_pos.mpr pullbackCost_pos,hC,lower_estimate axis_seed,hu⟩

theorem reduced_gap : 0 < jointValue ↔ (TypicalCost.H 8 56).Nonempty := by
  rw [←eight_gap]
  obtain ⟨c,C,hc,_,hl,hu⟩ := comparison_with_entire_image
  constructor
  · intro h
    by_contra! he
    rw [he.antisymm eight_range.1,mul_zero] at hu
    exact h.not_ge hu
  · intro h
    exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos h _)) hl

theorem conditional_exponent {M γ : ℝ} (hm : 0 < M) (hg : 0 < γ) (h : controls M γ) :
    allError ≤ max 1 ((M / pullbackCost⁻¹)^(2/53:ℝ)) * sevenError^(2*γ/53) :=
  transfer hm hg h (inv_pos.mpr pullbackCost_pos) (lower_estimate axis_seed)

theorem conditional_gap {M γ : ℝ} (hm : 0 < M) (hg : 0 < γ) (h : controls M γ)
    (h8 : (TypicalCost.H 8 56).Nonempty) : (TypicalCost.H 7 44).Nonempty :=
  seven_gap.mp (transfer_gap hm hg h (inv_pos.mpr pullbackCost_pos)
    (lower_estimate axis_seed) (eight_gap.mpr h8))

#print axioms comparison_with_entire_image
#print axioms reduced_gap
#print axioms conditional_exponent
#print axioms conditional_gap
end
end Ch6Upper.Plane56.ThinError
