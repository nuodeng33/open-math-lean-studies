import KSFinalCuAll
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace CarrierUnion

open Finset

namespace Width

/-- Normalized widths, after dividing all Hodge exponents by two. -/
def feasible (m a b : ℕ) := m*(m-1) ≤ m*a + (m-1)*b

def frontier (m a b : ℕ) :=
  feasible m a b ∧ ∀ i j, i ≤ a → j ≤ b → feasible m i j → i = a ∧ j = b

theorem floor (m : ℕ) (p : 2 ≤ m) (a b : ℕ) :
    feasible m a b ↔ (m-1 ≤ a ∨ m ≤ a+b) := by
  unfold feasible
  have e : m*(m-1) = (m-1)*m := Nat.mul_comm _ _
  have u : m*a + (m-1)*b = (m-1)*(a+b)+a := by
    rw [Nat.mul_add]
    have := Nat.sub_add_cancel (show 1 ≤ m by omega)
    have k : (m-1+1)*a = m*a := congrArg (· * a) this
    rw [Nat.add_mul,one_mul] at k
    omega
  constructor
  · intro h
    by_contra! low
    have w := Nat.mul_le_mul_left (m-1) (show a+b+1 ≤ m by omega)
    rw [Nat.mul_add,mul_one] at w
    omega
  rintro (h|h)
  · have := Nat.mul_le_mul_left m h
    omega
  have := Nat.mul_le_mul_left (m-1) h
  omega

theorem exact_frontier (m : ℕ) (p : 2 ≤ m) (a b : ℕ) :
    frontier m a b ↔ ((a = m-1 ∧ b = 0) ∨ (a < m-1 ∧ a+b=m)) := by
  simp only [frontier,floor m p]
  constructor
  · rintro ⟨e,q⟩
    by_cases h : m-1 ≤ a
    · have := q (m-1) 0 h (Nat.zero_le _) (.inl le_rfl)
      omega
    have := q a (m-a) le_rfl (by omega) (.inr (by omega))
    omega
  intro h
  exact ⟨by omega,fun i j u v k => by omega⟩

/-- Every strict interior point of this frontier loses some
non-negative weighted comparison against the two endpoints. -/
theorem invisible (m a b : ℕ) (p : 2 ≤ m) (h : frontier m a b)
    (i : 0 < a) (j : 0 < b) (u v : ℝ) (nu : 0 ≤ u) (nv : 0 ≤ v)
    (nonzero : u ≠ 0 ∨ v ≠ 0) :
    u*((m:ℝ)-1) < u*a+v*b ∨ v*m < u*a+v*b := by
  have f := (exact_frontier m p a b).mp h
  have e : (m:ℝ) = (a:ℝ)+b := by exact_mod_cast (show m=a+b by omega)
  have x : 0 < (a:ℝ) := by positivity
  have y : 0 < (b:ℝ) := by positivity
  rw [e]
  by_cases q : v < u
  · right
    linarith [mul_lt_mul_of_pos_right q x]
  left
  have w := mul_le_mul_of_nonneg_right (le_of_not_gt q) y.le
  rcases nonzero with r|r
  · linarith [lt_of_le_of_ne nu (Ne.symm r)]
  by_cases t : u = 0
  · have : 0 < v := lt_of_le_of_ne nv (Ne.symm r)
    rw [t]
    linarith [mul_pos this y]
  linarith [lt_of_le_of_ne nu (Ne.symm t)]

end Width

end CarrierUnion
end KSFinal
