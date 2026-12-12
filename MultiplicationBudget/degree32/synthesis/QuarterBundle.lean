import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

namespace MF25.QuarterBundle

variable {R : Type*} [CommRing R]

def P (A : R) : R :=
  (A+4)*(A+6)*(A+7)*(A^5 + 80*A^4 + 1625*A^3 + 13300*A^2 + 47544*A + 61650)

/-- Exact division identity, valid after specialization to any commutative ring. -/
theorem division_identity (A : R) :
    P A = (A+1)^2*(A+2)*(A+3)*(A^4 + 90*A^3 + 2432*A^2 + 30042*A + 186660) +
      (533880*A^3 + 4053060*A^2 + 10429020*A + 9237240) := by
  unfold P
  ring

theorem remainder (A : R) (h : (A+1)^2*(A+2)*(A+3) = 0) :
    P A = 533880*A^3 + 4053060*A^2 + 10429020*A + 9237240 := by
  rw [division_identity, h, zero_mul, zero_add]

theorem leading_coefficient : (533880 : ℕ) = 12*44490 := by decide

theorem even_quotient : Even (44490 : ℕ) := ⟨22245, rfl⟩

#print axioms division_identity
#print axioms remainder
#print axioms leading_coefficient
#print axioms even_quotient

end MF25.QuarterBundle
