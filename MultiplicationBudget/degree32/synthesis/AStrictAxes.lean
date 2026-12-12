import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace MF25.AStrictAxes

theorem strict_positive {l c : ℝ} (hc : 0 ≤ c) (hn : l ≠ 0 ∨ c ≠ 0) :
    0 < c^2 + 30*c*l^2 + 32*l^4 ∧ 0 < 3*c + 8*l^2 := by
  have hm := mul_nonneg hc (sq_nonneg l)
  rcases hn with hl | h
  · have hl₂ := sq_pos_of_ne_zero hl
    have hl₄ : 0 < l^4 := by
      rw [show 4 = 2*2 by decide, pow_mul]
      exact sq_pos_of_ne_zero hl₂.ne'
    constructor <;> linarith [sq_nonneg c]
  · have hc' := lt_of_le_of_ne hc (Ne.symm h)
    have hl₄ : 0 ≤ l^4 := by
      rw [show 4 = 2*2 by decide, pow_mul]
      exact sq_nonneg _
    constructor <;> linarith [sq_nonneg l, sq_pos_of_ne_zero h]

/-- Subtracting the last row from the first forces X*R = 4*Q.
The two branches of X*H = 0 then give the same zero solution. -/
theorem axes_zero {X R H Q Z : ℝ} (hx : X*H = 0)
    (e₁ : -Z - 4*X*R - 3*X*Q + 4*Q = 0)
    (e₂ : -3*R - 3*Q + 4*H = 0)
    (e₃ : 10*X*R + 12*X*Q - 18*R - 4*Q + 20*H = 0)
    (e₄ : -Z - 2*X*R - 3*X*Q - 4*Q = 0) :
    R = 0 ∧ H = 0 ∧ Q = 0 ∧ Z = 0 := by
  have hrq : X*R = 4*Q := by linear_combination (e₄ - e₁)/2
  rcases mul_eq_zero.mp hx with h | h
  · subst X
    constructor
    · linarith
    · exact ⟨by linarith, by linarith, by linarith⟩
  · subst H
    have hr : R = -Q := by linear_combination -e₂/3
    have hxq : X*Q = -4*Q := by linear_combination X*hr - hrq
    have hq : Q = 0 := by linarith
    exact ⟨by linarith, rfl, hq, by linarith⟩

#print axioms strict_positive
#print axioms axes_zero

end MF25.AStrictAxes
