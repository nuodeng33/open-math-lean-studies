import ScaleReturnAlmost

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

open Filter

noncomputable def magnify (a n : ℕ) : ℝ := ((n:ℝ)+2) ^ (a+1)

theorem exponential_margin (a : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((n:ℝ)+2) ^ a - magnify a n ≤ (n:ℝ) * (-1/2) := by
  obtain ⟨n₀, hn⟩ := exists_nat_gt (2*C)
  filter_upwards [eventually_ge_atTop n₀] with n h
  have hn' : C ≤ (n:ℝ)/2 := by linarith [Nat.cast_le (α := ℝ) |>.mpr h]
  unfold magnify
  rw [pow_succ]
  have hp : 1 ≤ ((n:ℝ)+2)^a :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hm := mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ ((n:ℝ)+2)^a)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end ScaleReturn
