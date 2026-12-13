import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace MF25.ALinearLine

theorem first_system (x y s a : ℝ) (hy : y ≠ 0)
    (h₁ : 3*y*s/4 - 5*x/4 = 0) (h₂ : -5*y*s/8 + 5*x/8 = 0)
    (h₃ : -5*a/4 = 0) : x = 0 ∧ a = 0 ∧ s = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -2*h₁ - 12*h₂/5
  · linear_combination -4*h₃/5
  · apply mul_left_cancel₀ hy
    linear_combination -2*h₁ - 4*h₂

theorem second_system (lam A B u v : ℝ) (hu : u = 2*A)
    (hv : v = -18*u) (hz : v = 0) (hb : 8*B + (3/2 - 12*lam^3)*u = 0) :
    A = 0 ∧ B = 0 := by
  have h : u = 0 := by linear_combination (hv - hz)/18
  rw [h] at hb
  exact ⟨by linear_combination (h - hu)/2, by linear_combination hb/8⟩

#print axioms first_system
#print axioms second_system

end MF25.ALinearLine
