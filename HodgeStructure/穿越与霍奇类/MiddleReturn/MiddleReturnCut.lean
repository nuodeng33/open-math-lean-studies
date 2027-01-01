import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Nilpotent.Basic

namespace MiddleReturn

variable {R : Type*} [Ring R]

def cut (q r : R) := (1 - q) * (1 - r)

theorem cut_left {q r : R} (hq : q * q = q) : q * cut q r = 0 := by
  rw [cut, ← mul_assoc, mul_sub q, mul_one, hq, sub_self, zero_mul]

theorem cut_right {q r : R} (hr : r * r = r) : cut q r * r = 0 := by
  rw [cut, mul_assoc, sub_mul (1:R) r, one_mul, hr, sub_self, mul_zero]

theorem cut_idem {q r : R} (hq : q * q = q) (hr : r * r = r) (h : r * q = 0) :
    cut q r * cut q r = cut q r := by
  have hrP : r * cut q r = 0 := by
    rw [cut, ← mul_assoc, mul_sub r, mul_one, h, sub_zero, mul_sub, mul_one, hr, sub_self]
  calc
    _ = (1 - q) * ((1 - r) * cut q r) := by rw [← mul_assoc]; rfl
    _ = cut q r := by
      rw [sub_mul (1:R) r, one_mul, hrP, sub_zero, sub_mul, one_mul, cut_left hq, sub_zero]

end MiddleReturn
