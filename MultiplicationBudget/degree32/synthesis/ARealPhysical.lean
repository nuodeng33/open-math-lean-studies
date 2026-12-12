import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.ARealPhysical

theorem quadratic_positive {x : ℝ} (hx : 0 ≤ x) : 0 < x^2 + 30*x + 32 := by
  linarith only [sq_nonneg x, hx]

theorem cubic_positive {x : ℝ} (hx : 0 ≤ x) : 0 < 2*x^3 - 3*x^2 + 18*x + 48 := by
  linarith only [mul_nonneg hx (sq_nonneg (4*x-3)), hx]

variable {K : Type*} [Field K] [CharZero K] {a b L U W G : K}

theorem recover_G (hn : a ≠ 0 ∨ b ≠ 0)
    (hu : U + 3*a*L = 0) (hw : W + 3*b*L = 0)
    (ha : a*(G-1/2) + L*(U+2*a*L) = 0)
    (hb : b*(G-1/2) + L*(W+2*b*L) = 0) :
    G = L^2 + 1/2 := by
  rcases hn with h | h
  · apply mul_left_cancel₀ h
    linear_combination ha - L*hu
  · apply mul_left_cancel₀ h
    linear_combination hb - L*hw

theorem joint_zero (hn : a ≠ 0 ∨ b ≠ 0)
    (hu : U + 3*a*L = 0) (hw : W + 3*b*L = 0)
    (ha : a*(G-1/2) + L*(U+2*a*L) = 0)
    (hb : b*(G-1/2) + L*(W+2*b*L) = 0)
    (eu : (2*G - 2*L^2 - 1)*U = 4*a*L*(L^2 + 3/4))
    (ew : (2*G - 2*L^2 - 1)*W = 4*b*L*(L^2 + 3/4))
    (hp : L^2 + 3/4 ≠ 0) : U = 0 ∧ W = 0 ∧ L = 0 := by
  have hg := recover_G hn hu hw ha hb
  have hz : 2*G - 2*L^2 - 1 = 0 := by linear_combination 2*hg
  rw [hz, zero_mul] at eu ew
  have hl : L = 0 := by
    rcases hn with h | h
    · have h' := (mul_eq_zero.mp eu.symm).resolve_right hp
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) h)
    · have h' := (mul_eq_zero.mp ew.symm).resolve_right hp
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) h)
  exact ⟨by simpa [hl] using hu, by simpa [hl] using hw, hl⟩

#print axioms quadratic_positive
#print axioms cubic_positive
#print axioms recover_G
#print axioms joint_zero

end MF25.ARealPhysical
