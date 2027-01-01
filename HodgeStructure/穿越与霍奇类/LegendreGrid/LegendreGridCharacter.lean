import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace LegendreGrid

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def χ (x : F) := quadraticChar F x

theorem chi_zero : χ (0 : F) = 0 := by simp [χ]
theorem chi_one : χ (1 : F) = 1 := by simp [χ]

theorem sign_of {x : F} (hx : x ≠ 0) : χ x = 1 ∨ χ x = -1 :=
  sq_eq_one_iff.mp (quadraticChar_sq_one hx)

theorem norm_of {x : F} (hx : x ≠ 0) : χ x * χ x = 1 := by
  rw [← sq]; exact quadraticChar_sq_one hx

theorem chi_mul (x y : F) : χ (x * y) = χ x * χ y := by
  unfold χ
  exact map_mul _ _ _

theorem chi_shift (x : F) : χ (-x) = χ (-1 : F) * χ x := by
  rw [← chi_mul, neg_one_mul]

theorem chi_sum (h : ringChar F ≠ 2) : ∑ x : F, χ x = 0 :=
  quadraticChar_sum_zero h

end LegendreGrid
