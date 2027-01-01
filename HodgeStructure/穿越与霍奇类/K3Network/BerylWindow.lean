import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KSBeryl
open Finset

def weight (Q i : ℕ) : ℕ := i * (Q-i)

theorem sum_poly (Q n : ℤ) :
    let F (x : ℤ) := 5*Q^2*x*(x-1)*(2*x-1) -
      15*Q*x^2*(x-1)^2 + x*(x-1)*(2*x-1)*(3*x^2-3*x-1)
    F (n+1) = F n + 30*(n*(Q-n))^2 := by
  dsimp
  ring

theorem sum_window {Q n : ℕ} (h : n ≤ Q) :
    let x := (n : ℤ)
    let v := (Q : ℤ)
    30 * (∑ i ∈ range n, (weight Q i : ℤ)^2) =
      5*v^2*x*(x-1)*(2*x-1) - 15*v*x^2*(x-1)^2 +
      x*(x-1)*(2*x-1)*(3*x^2-3*x-1) := by
  dsimp
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : n ≤ Q := by omega
    rw [sum_range_succ, mul_add, ih h', Nat.cast_succ, weight, Nat.cast_mul, Nat.cast_sub h']
    exact (sum_poly Q n).symm

theorem mass (Q N : ℕ) :
    30 * (∑ i ∈ range N, (weight Q i)^2) ≤ Q^5 := by
  have cut : (∑ i ∈ range N, (weight Q i)^2) ≤
      (∑ i ∈ range Q, (weight Q i)^2) := by
    rcases le_total N Q with h | h
    · exact sum_le_sum_of_subset (range_mono h)
    · apply le_of_eq
      symm
      apply sum_subset (range_mono h)
      intro x _ hx
      simp only [mem_range, not_lt] at hx
      simp [weight, Nat.sub_eq_zero_of_le hx]
  refine (Nat.mul_le_mul_left 30 cut).trans ?_
  have e : 30 * (∑ i ∈ range Q, (weight Q i : ℤ)^2) + (Q : ℤ) = (Q : ℤ)^5 := by
    rw [sum_window le_rfl]
    ring
  have e' : 30 * (∑ i ∈ range Q, (weight Q i)^2) + Q = Q^5 := by exact_mod_cast e
  exact (Nat.le_add_right _ _).trans e'.le

end KSBeryl