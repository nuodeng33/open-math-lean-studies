import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

namespace MF25.QuarterSwap

/-- Two equal off-diagonal counts contribute an even number to the total. -/
theorem swap_parity {total d n01 n10 n00 n11 : ℕ} (he : Even total)
    (ht : total = d + n01 + n10 + n00 + n11) (hs : n01 = n10) :
    d % 2 = (n00 + n11) % 2 := by
  obtain ⟨k, hk⟩ := he
  omega

theorem swap_parity_44478 {d n01 n10 n00 n11 : ℕ}
    (ht : 44478 = d + n01 + n10 + n00 + n11) (hs : n01 = n10) :
    d % 2 = (n00 + n11) % 2 :=
  swap_parity ⟨22239, rfl⟩ ht hs

variable {R : Type*} [CommRing R]

theorem division_identity (A : R) :
    (A+7)*(3*A^2 + 42*A + 123) =
      3*((A+1)^2*(A+3)) + (48*A^2 + 396*A + 852) := by
  ring

theorem remainder (A : R) (h : (A+1)^2*(A+3) = 0) :
    (A+7)*(3*A^2 + 42*A + 123) = 48*A^2 + 396*A + 852 := by
  rw [division_identity, h, mul_zero, zero_add]

theorem total_decomposition : (533880 : ℕ) = 12*44478 + 3*48 := by decide

#print axioms swap_parity
#print axioms swap_parity_44478
#print axioms division_identity
#print axioms remainder
#print axioms total_decomposition

end MF25.QuarterSwap
