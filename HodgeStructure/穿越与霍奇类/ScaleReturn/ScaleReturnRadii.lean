import ScaleReturnCount

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

noncomputable def radius (b : ℝ) (L j : ℕ) : ℝ := b ^ ((L+2) ^ j)

theorem radius_zero (b : ℝ) (L : ℕ) : radius b L 0 = b := by
  simp [radius]

theorem radius_next (b : ℝ) (L j : ℕ) :
    radius b L (j + 1) = radius b L j ^ (L+2) := by
  unfold radius
  rw [pow_succ,pow_mul]

theorem radius_mono {b : ℝ} (hb : 2 ≤ b) (L : ℕ) : Monotone (radius b L) := by
  intro i j hij
  exact pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ b) (Nat.pow_le_pow_right (by omega) hij)

theorem radius_base {b : ℝ} (hb : 2 ≤ b) (L j : ℕ) : b ≤ radius b L j := by
  simpa [radius_zero] using radius_mono hb L (Nat.zero_le j)

theorem radius_double {b : ℝ} (hb : 2 ≤ b) (L j : ℕ) :
    2 * radius b L j ≤ radius b L (j+1) := by
  rw [radius_next]
  have h := hb.trans (radius_base hb L j)
  calc
    _ ≤ radius b L j ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

end ScaleReturn
