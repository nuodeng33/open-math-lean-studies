import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.CFifthQuadratic

variable {F : Type*} [Field F]

theorem square_obstruction {b M : F} (hb : b ≠ 0) (hm : M ≠ 0) (he : b*M^2 = 0) :
    False := mul_ne_zero hb (pow_ne_zero 2 hm) he

theorem even_scale {u z : ℤ} (he : 3*z = 4*u) : Even z := by
  exact ⟨2*u-z, by omega⟩

variable [CharZero F]

/-- A nonzero right side already rules out m = 0. -/
theorem nonzero_factor {m n2 Z : F} (he : 2*m*n2 = 5*Z/8) (hz : Z ≠ 0) :
    m ≠ 0 := by
  intro hm
  apply hz
  linear_combination (16*n2*hm - 8*he)/5

/-- Subtracting b times the first equation eliminates both M and Z.
The remaining product is nonzero because b and D are nonzero. -/
theorem quadratic_obstruction {b D M Z n2 n1 : F} (hb : b ≠ 0) (hd : D ≠ 0)
    (h₂ : n2 = -15*D^2/16) (h₁ : n1 = -35*b*D^3/16)
    (e₁ : 2*M*n2 = 5*Z/8) (e₂ : 2*n2*(b*M+n1) = 5*b*Z/8) : False := by
  have hp : n2*n1 = 0 := by linear_combination (e₂ - b*e₁)/2
  rw [h₂, h₁] at hp
  have hn₂ : -15*D^2/16 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) (by norm_num)
  have hn₁ : -35*b*D^3/16 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 3 hd)) (by norm_num)
  exact mul_ne_zero hn₂ hn₁ hp

#print axioms square_obstruction
#print axioms even_scale
#print axioms nonzero_factor
#print axioms quadratic_obstruction

end MF25.CFifthQuadratic
