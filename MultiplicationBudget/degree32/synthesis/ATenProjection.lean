import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MF25.ATenProjection

theorem linearized_solution {K : Type*} [Field K] [CharZero K] {y w q A : K}
    (hw : w ≠ 0) (hy : 32⁻¹ * y = -1/(8*w))
    (ha : -3*q*y^2/16 - A/8 = 0) :
    A*w^2 = -24*q ∧ y = -4/w := by
  have he : y = -4/w := by
    field_simp at hy ⊢
    linear_combination hy/8
  rw [he] at ha
  field_simp at ha
  exact ⟨by linear_combination -ha/16, he⟩

theorem positive_iff {w A q t : ℝ} (hw : w ≠ 0) (ha : A ≠ 0)
    (he : A*t^9 = -24*q/w^2) : 0 < t ↔ A*q < 0 := by
  have hp : 0 < A^2*w^2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hw)
  have hx : A^2*w^2*t^9 = 24*(-(A*q)) := by
    calc
      _ = A*w^2*(A*t^9) := by ring
      _ = _ := by rw [he]; field_simp
  rw [← (show Odd (9 : ℕ) from ⟨4, rfl⟩).pow_pos_iff,
    ← mul_pos_iff_of_pos_left hp, hx, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 24),
    neg_pos]

theorem count_recovery {n : ℕ} (hn : 24*n + 12*(3+3+9) = 11*12*13) : n = 64 := by
  omega

theorem counts :
    (40 : ℕ)+12+3+9 = 64 ∧ (44 : ℕ)+2+18 = 64 ∧
    (40 : ℕ)*9 + 24*8 + 44*8 + 2*20 = 236*4 := by norm_num

theorem signed_product {a q t w : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hw : w ≠ 0) (he : a*t^9 = -24*q/w^2) : 0 < (-t*a)*q := by
  rw [mul_assoc]
  have hp := positive_iff hw ha he
  rcases lt_or_gt_of_ne ht with hn | hn
  · have h := lt_of_le_of_ne (le_of_not_gt (mt hp.mpr (not_lt_of_ge hn.le)))
      (mul_ne_zero ha hq).symm
    exact mul_pos (neg_pos.mpr hn) h
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hn) (hp.mp hn)

theorem signed_count {r s : ℕ} (he : 2*((r : ℤ)-s) = (4+2)-(-4-1-1)) :
    r = s+6 ∧ 6 ≤ r+s := by
  omega

end MF25.ATenProjection
