import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MF25.AQuadraticLineEnds

theorem alternatives (x lam P d a S : ℝ) (hx : x ≠ 0) (hs : S ≠ 0) (ha : a ≠ 0)
    (hz : lam*d = 0)
    (h₁ : 4*x^3*a - x*S*d + 2*lam*P = 0)
    (h₂ : 4*((x-1)*lam+1)*P + (2*x^2-2*x+1)*S*d = 0)
    (h₃ : 2*(2*lam-1)*P + (8*x^2+2*x-1)*S*d = 0) :
    (d = 0 ∧ x = -1 ∧ lam = 1/2 ∧ P = 4*a) ∨
    (lam = 0 ∧ S*d = 4*x^2*a ∧ 18*x^2 + 2*x - 1 = 0) := by
  by_cases hd : d = 0
  · left
    rw [hd] at h₁ h₂ h₃
    have hp : P ≠ 0 := by
      intro hp0
      rw [hp0] at h₁
      apply mul_ne_zero (pow_ne_zero 3 hx) ha
      linear_combination h₁ / 4
    have hl : lam = 1/2 := by
      apply mul_right_cancel₀ hp
      linear_combination h₃ / 4
    rw [hl] at h₁ h₂
    have hxm : x = -1 := by
      apply mul_right_cancel₀ hp
      linear_combination h₂ / 2
    rw [hxm] at h₁
    exact ⟨hd, hxm, hl, by linear_combination h₁⟩
  · right
    have hl := (mul_eq_zero.mp hz).resolve_right hd
    rw [hl] at h₁ h₂ h₃
    refine ⟨hl, ?_, ?_⟩
    · apply mul_left_cancel₀ hx
      linear_combination -h₁
    · apply mul_right_cancel₀ (mul_ne_zero hs hd)
      linear_combination h₂ + 2*h₃

theorem count : (24338 : ℕ) + 2*(3 + 2*7 + 9*3) = 24426 := by decide

#print axioms alternatives
#print axioms count

end MF25.AQuadraticLineEnds
