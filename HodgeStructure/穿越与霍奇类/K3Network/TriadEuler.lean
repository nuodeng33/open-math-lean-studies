import TriadRanks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Square-zero contribution to the exterior Euler function. -/

open Finset

namespace KSTriad

def alternating (n k : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (-1 : ℤ)^i * (n.choose (k-i) : ℤ)

def weighted (n k : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (-1 : ℤ)^i * (i+1) * (n.choose (k-i) : ℤ)

theorem alt_step (n k : ℕ) :
    alternating n (k+1) + alternating n k = (n.choose (k+1) : ℤ) := by
  unfold alternating
  rw [sum_range_succ']
  simp only [Nat.add_sub_add_right,pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
  simp

theorem weight_step (n k : ℕ) :
    weighted n (k+1) + weighted n k = alternating n (k+1) := by
  unfold weighted alternating
  rw [sum_range_succ', sum_range_succ' (f := fun i => (-1 : ℤ)^i * (n.choose (k+1-i) : ℤ))]
  rw [add_right_comm, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_add_right,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem alt_closed (n k : ℕ) :
    alternating (n+1) k = (n.choose k : ℤ) := by
  induction k with
  | zero => simp [alternating]
  | succ k ih =>
    have h := alt_step (n+1) k
    rw [ih,Nat.choose_succ_succ,Nat.cast_add] at h
    exact add_right_cancel (h.trans (add_comm _ _))

theorem weight_closed (n k : ℕ) :
    weighted (n+2) k = (n.choose k : ℤ) := by
  induction k with
  | zero => simp [weighted]
  | succ k ih =>
    have h := weight_step (n+2) k
    rw [ih,alt_closed,Nat.choose_succ_succ,Nat.cast_add] at h
    exact add_right_cancel (h.trans (add_comm _ _))

theorem euler_rank (k : ℕ) (hk : 0 < k) :
    (∑ j ∈ range k, (-1 : ℤ)^j * (j+1) * (Nat.choose 87 (k-1-j) : ℤ)) * 4 =
      (rankAt 87 k : ℤ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change weighted (85+2) t * 4 = ((4 * Nat.choose 85 t : ℕ) : ℤ)
  rw [weight_closed, Nat.cast_mul, Nat.cast_ofNat,mul_comm]

end KSTriad