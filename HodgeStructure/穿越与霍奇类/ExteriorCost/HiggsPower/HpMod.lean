import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases

namespace HiggsPower

theorem mod_value (a b c : ℕ) (h : b % a = c)
    (p : Nat.Coprime c a) : Nat.Coprime a b := by
  unfold Nat.Coprime at *
  rw [Nat.gcd_rec a b, h]
  exact p

theorem small (a b : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6)
    (h : a = 2 ∨ a = 4 ∨ a = 6 → b % 2 ≠ 0)
    (k : a = 3 ∨ a = 6 → b % 3 ≠ 0) (l : a = 5 → b % 5 ≠ 0) :
    Nat.Coprime a b := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · have j : b % 1 = 0 := by omega
    exact mod_value _ _ _ j (by decide)
  · have j : b % 2 = 1 := by omega
    exact mod_value _ _ _ j (by decide)
  · have j : b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases j with j|j <;> exact mod_value _ _ _ j (by decide)
  · have j : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases j with j|j <;> exact mod_value _ _ _ j (by decide)
  · have j : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
    rcases j with j|j|j|j <;> exact mod_value _ _ _ j (by decide)
  · have j : b % 6 = 1 ∨ b % 6 = 5 := by omega
    rcases j with j|j <;> exact mod_value _ _ _ j (by decide)

end HiggsPower
