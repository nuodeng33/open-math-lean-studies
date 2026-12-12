import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.QuarterSelf

variable {F : Type*} [Field F] [CharZero F]

/-- Eliminate h before cancelling the nonzero factor 12*n. -/
theorem eliminate {h c p n k B : F} (hb : B = c^2 - 2*c*p - 2*p^2)
    (eh : h*B = 12*n^2)
    (ek : c*h*(2*c^2 + c*p - 3*k + p^2) - 24*c*n^2 - 96*k*n = 0)
    (hn : n ≠ 0) :
    (3*c*n + 8*B)*k = 5*c*p*(c+p)*n ∧ B ≠ 0 := by
  have h12 : (12 : F) ≠ 0 := by norm_num
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero h12 hn)
    linear_combination c*(2*c^2 + c*p - 3*k + p^2)*eh - B*ek - 24*c*n^2*hb
  · intro hz
    rw [hz, mul_zero] at eh
    exact mul_ne_zero h12 (pow_ne_zero 2 hn) eh.symm

/-- The second equation forces f = 3*r, leaving 8*r^3 = 0. -/
theorem joint_zero {r f : F} (e₁ : r^2*(3*f-r) = 0) (e₂ : (f-3*r)^2 = 0) :
    f = 0 ∧ r = 0 := by
  have hf : f = 3*r := sub_eq_zero.mp (Classical.byContradiction fun h => pow_ne_zero 2 h e₂)
  rw [hf] at e₁
  have he : 8*r^3 = 0 := by linear_combination e₁
  have hr : r = 0 := Classical.byContradiction fun h =>
    mul_ne_zero (by norm_num : (8 : F) ≠ 0) (pow_ne_zero 3 h) he
  exact ⟨by rw [hf, hr, mul_zero], hr⟩

#print axioms eliminate
#print axioms joint_zero

end MF25.QuarterSelf
