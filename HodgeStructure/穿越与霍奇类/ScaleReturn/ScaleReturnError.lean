import ScaleReturnRadii

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

theorem tail_small {b B : ℝ} (hb : 2 ≤ b) (hB : B ≤ b) (L j : ℕ) :
    B / radius b L (j+1) ≤ 1 / radius b L j ^ L := by
  rw [radius_next]
  have h := hb.trans (radius_base hb L j)
  have hr : 0 < radius b L j := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add,mul_comm B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hB.trans ((radius_base hb L j).trans (by nlinarith))

theorem log_budget {b : ℝ} (hb : 2 ≤ b) (L j : ℕ) :
    Real.log (Real.log (radius b L j)) =
      j * Real.log ((L:ℝ)+2) + Real.log (Real.log b) := by
  have hb' : 0 < Real.log b := Real.log_pos (by linarith)
  unfold radius
  rw [Real.log_pow]
  push_cast
  rw [Real.log_mul (by positivity) hb'.ne',Real.log_pow]

end ScaleReturn
