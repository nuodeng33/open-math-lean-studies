import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionSecondSplit

variable {F : Type*} [Field F] [CharZero F]

/-- Clear the nonzero denominator and complete the square. -/
theorem square_obstruction {z : F} (hz : z ≠ 0)
    (he : z/2 + 1 + 4/z - 2/3 = 0) : (3*z + 1)^2 = -71 := by
  have hp : 3*z^2 + 2*z + 24 = 0 := by
    calc
      _ = 6*z*(z/2 + 1 + 4/z - 2/3) := by field_simp; ring
      _ = 0 := by rw [he, mul_zero]
  linear_combination 3*hp

theorem second_split {W U s D7 L : F}
    (hl : 2*L = 3) (hw : W = U) (hs : W-U-2*s = 0)
    (hd : D7 = L*U/4) (he : s+D7 = 0) : U = 0 ∧ s = 0 := by
  have h0 : s = 0 := by linear_combination (hw - hs)/2
  refine ⟨?_, h0⟩
  linear_combination (8*he - 8*h0 - 8*hd - U*hl)/3

theorem integer_obstruction (z : ℤ) : (3*z+1)^2 ≠ -71 := by
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (-71 : ℤ) < 0) (sq_nonneg _))

#print axioms square_obstruction
#print axioms second_split
#print axioms integer_obstruction

end MF25.ReflectionSecondSplit
