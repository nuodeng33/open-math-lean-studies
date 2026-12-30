import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring

namespace Folio

def Whole (x : ℚ) := ∃ d : ℤ, (d : ℚ) = x

theorem w_int (a : ℤ) : Whole a := ⟨a,rfl⟩
theorem w_zero : Whole 0 := ⟨0,Int.cast_zero⟩
theorem w_one : Whole 1 := ⟨1,Int.cast_one⟩
theorem w_mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, Int.cast_mul _ _⟩

theorem w_add {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, Int.cast_add _ _⟩

theorem w_sub {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, Int.cast_sub _ _⟩

def den (t : ℚ) : ℚ := t.den

theorem den_int (t : ℚ) : Whole (den t) := ⟨t.den,by simp [den]⟩

theorem den_nonzero (t : ℚ) : den t ≠ 0 := by
  simp [den]

theorem recover_num (t : ℚ) : den t*t = t.num := by
  rw [mul_comm, ←eq_div_iff (den_nonzero t)]
  exact t.num_div_den.symm

theorem den_mul (t : ℚ) : Whole (den t*t) := ⟨t.num,(recover_num t).symm⟩

end Folio
