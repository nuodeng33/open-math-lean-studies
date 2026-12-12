import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ReflectionSecondShift

variable {K : Type*} [Field K] [CharZero K]

/-- The quadratic relation needs no division by H or x. -/
theorem quadratic_shift {η x H h₁ h₀ : K} (he : η = x*H)
    (hq : -H*x^2/6 + h₁*x + h₀ = 0) (hh : h₁ = η/2) :
    3*H*h₀ + 4*h₁^2 = 0 := by
  rw [he] at hh
  rw [hh] at hq ⊢
  linear_combination 3*H*hq

omit [CharZero K] in
theorem proportional {F J v β : K} (hf : v*F = β) (hj : v*J = 5*β) (hb : β ≠ 0) :
    J = 5*F := by
  have hv : v ≠ 0 := fun hz => hb (by rw [← hf, hz, zero_mul])
  apply mul_left_cancel₀ hv
  linear_combination hj - 5*hf

/-- The four rows containing f or g already force 28 = 0. -/
theorem four_row_obstruction {a l f g h k : K}
    (e₂ : -h*a - k*l + 3*f + 9 = 0) (e₃ : f+3 = 0)
    (e₅ : -2*h*a - 2*k*l + 16*f - g + 8 = 0) (e₆ : 8*f - 2*g = 0) : False := by
  have hn : (28 : K) = 0 := by linear_combination 2*e₂ + 6*e₃ - e₅ + e₆/2
  exact (by norm_num : (28 : K) ≠ 0) hn

theorem shift_inconsistent {a l b f g d e h k : K}
    (_hdet : d*k - e*h ≠ 0) (_e₁ : d*a + e*l = 0)
    (e₂ : -h*a - k*l + 3*f + 9 = 0) (e₃ : f+3 = 0)
    (_e₄ : -3*b - d*a - e*l = 0)
    (e₅ : -2*h*a - 2*k*l + 16*f - g + 8 = 0) (e₆ : 8*f - 2*g = 0) : False :=
  four_row_obstruction e₂ e₃ e₅ e₆

#print axioms quadratic_shift
#print axioms proportional
#print axioms four_row_obstruction
#print axioms shift_inconsistent

end MF25.ReflectionSecondShift
