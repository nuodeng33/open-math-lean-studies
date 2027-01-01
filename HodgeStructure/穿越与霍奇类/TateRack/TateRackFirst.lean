import TateRackMedian

namespace TateRack

open Nat

variable {q i : ℕ} {t : ℝ}

theorem choose_two_real (hq : 2 ≤ q) :
    (q:ℝ)^2 ≤ 4 * (q.choose 2 : ℝ) := by
  have hn : q.descFactorial 2 = 2 * q.choose 2 := by
    rw [descFactorial_eq_factorial_mul_choose, factorial_two]
  rw [descFactorial, descFactorial, descFactorial_zero, Nat.sub_zero, mul_one] at hn
  have hm : ((q - 1 : ℕ):ℝ) * q = 2 * (q.choose 2 : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hm
  have ht : (2:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr ht)]

theorem weighted (h : Fit q i t) (ht : 0 < t) :
    ((q:ℝ)*t^i)^2 * (1+t^2)^(q-2) ≤ 8 * takeWeight q i t := by
  rw [mul_pow]
  calc
    _ ≤ 4 * q.choose 2 * (t^i)^2 * (1+t^2)^(q-2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (choose_two_real h.size) (sq_nonneg _)) (by positivity)
    _ = 4 * (q.choose 2 * (t^i)^2 * (1+t^2)^(q-2)) := by ring
    _ ≤ _ := by linarith only [(assigned h ht).2]

end TateRack
