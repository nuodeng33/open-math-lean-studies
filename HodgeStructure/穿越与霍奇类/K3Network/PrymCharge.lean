import Mathlib.Data.Int.Basic

namespace KSPrym

theorem charge (q r : ℤ) (balance : 2*(16-12)*q + 2*r = 0) :
    r = -4*q := by omega

theorem first_pair (a b c d : ℕ) (q r : ℤ)
    (left : (a : ℤ) - b = 62*q)
    (right : (c : ℤ) - d = 8*r)
    (balance : 2*(16-12)*q + 2*r = 0)
    (needed : a ≠ b ∨ c ≠ d) :
    (62 ≤ a + b ∧ 32 ≤ c + d) ∧
    (a+b+c+d = 94 →
      (a = 62 ∧ b = 0 ∧ c = 0 ∧ d = 32) ∨
      (a = 0 ∧ b = 62 ∧ c = 32 ∧ d = 0)) := by
  have h := charge q r balance
  by_cases pos : q > 0 <;> omega

end KSPrym