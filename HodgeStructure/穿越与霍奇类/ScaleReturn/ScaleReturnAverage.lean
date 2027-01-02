import ScaleReturnChoice

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem choose_avoiding (N : Ω → ℕ) (bad : Set Ω) (m : ℕ)
    (hint : Integrable (fun x => (N x : ℝ)) μ)
    (h : (∫ x, (N x : ℝ) ∂μ) + (m + 1 : ℝ) * μ.real bad < m + 1) :
    ∃ x, N x ≤ m ∧ x ∉ bad := by
  have hm := expected_lower N hint m
  have hsum : μ.real {x | (m + 1 : ℝ) ≤ (N x : ℝ)} + μ.real bad < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m + 1 : ℝ) by positivity)
    rw [mul_add,mul_one]
    exact lt_of_le_of_lt (add_le_add_left hm _) h
  obtain ⟨x,hx,hb⟩ := missing_point hsum
  refine ⟨x,?_,hb⟩
  change ¬ ((m : ℝ) + 1 ≤ (N x : ℝ)) at hx
  rw [←Nat.cast_add_one, Nat.cast_le] at hx
  omega

end ScaleReturn
