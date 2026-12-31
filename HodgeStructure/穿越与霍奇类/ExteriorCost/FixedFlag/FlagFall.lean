import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Finite descent estimates for the numerical part of the threefold test. -/

namespace FixedFlag

def triangle : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

theorem twice (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    ring

def sum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum a n + a n

theorem descent {a : ℕ → ℕ} {s : ℕ}
    (h : ∀ t, s ≤ t → a (t+1) ≤ a t - 1) (k : ℕ) :
    a (s+k) ≤ a s - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have f := h (s+k) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem expiry {a : ℕ → ℕ} {s p : ℕ}
    (h : ∀ t, s ≤ t → a (t+1) ≤ a t - 1) (hp : a s ≤ p)
    (t : ℕ) (ht : s+p ≤ t) : a t = 0 := by
  have f := descent h (t-s)
  rw [Nat.add_sub_of_le (by omega : s ≤ t)] at f
  omega

theorem credit (a : ℕ → ℕ) {s p : ℕ} (hp : ∀ t, a t ≤ p)
    (h : ∀ t, s ≤ t → a (t+1) ≤ a t - 1) (n : ℕ) :
    sum a n + triangle (p - (n - s)) ≤ s * p + triangle p := by
  have bound (j : ℕ) : sum a j ≤ j * p := by
    induction j with
    | zero => simp [sum]
    | succ j ih =>
      rw [sum, Nat.add_mul, one_mul]
      exact Nat.add_le_add ih (hp j)
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    by_cases hns : n < s
    · rw [Nat.sub_eq_zero_of_le (show n+1 ≤ s by omega), Nat.sub_zero]
      exact Nat.add_le_add_right (le_trans (bound _) (Nat.mul_le_mul_right _ hns)) _
    · have ha := descent h (n-s)
      rw [Nat.add_sub_of_le (by omega : s ≤ n)] at ha
      have hn := hp s
      rw [sum]
      cases f : p - (n - s) with
      | zero =>
        rw [show p - (n+1-s) = 0 by omega, triangle]
        rw [f, triangle] at ih
        omega
      | succ k =>
        rw [f, triangle] at ih
        rw [show p - (n+1-s) = k by omega]
        omega

theorem growth {a b : ℕ → ℕ} (h : ∀ t, b (t+1) ≤ b t + a t) (n : ℕ) :
    b n ≤ b 0 + sum a n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ← Nat.add_assoc]
    exact le_trans (h n) (Nat.add_le_add_right ih _)

end FixedFlag
