module

public import LogRank.TotalAlphabet

/-! A dyadic double-logarithm threshold with an absolute constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


theorem threshold_size (m : ℕ) : limit (4^(m+1)) ≤ 2^(6*m+19) := by
  have h : 4^(m+1)+1 ≤ 2^(2*(m+1)+1) := by
    rw [pow_succ (2:ℕ) (2*(m+1)),pow_mul (2:ℕ) 2,show (2:ℕ)^2=4 by decide]
    have := Nat.one_le_pow (m+1) 4 (by decide)
    omega
  unfold limit
  apply le_trans (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left h 3))
  rw [show (1024:ℕ) = 2^10 by decide,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem threshold_root (hm : 1 ≤ m) (hr : 2^(2^(26*m)) ≤ r) :
    (2 ^ limit (4^(m+1)))^m ≤ r := by
  rw [← pow_mul]
  apply le_trans _ hr
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.mul_le_mul (threshold_size m) (Nat.lt_two_pow_self.le))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem threshold_r (hr : 2^(2^(26*m)) ≤ r) : 2^m ≤ r := by
  apply le_trans _ hr
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : m ≤ 26*m) Nat.lt_two_pow_self.le

theorem near_root (hm : 1 ≤ m) (hr : 2^(2^(26*m)) ≤ r) :
    ∃ b, 2 ^ limit (4^(m+1)) ≤ b ∧ r ≤ b^m ∧ b^m ≤ r^2 := by
  have hr' := threshold_r hr
  have hv := Nat.one_le_pow m 2 (by decide)
  let P (b : ℕ) := r ≤ b^m
  have h : ∃ b, P b := by
    refine ⟨r,?_⟩
    simpa using Nat.pow_le_pow_right (by omega : 0 < r) hm
  classical
  let b := Nat.find h
  have hb : r ≤ b^m := Nat.find_spec h
  have low : 2 ^ limit (4^(m+1)) ≤ b := by
    by_contra! ht
    exact not_lt_of_ge ((threshold_root hm hr).trans hb)
      (Nat.pow_lt_pow_left ht (by omega))
  have hb₁ := room_base low
  have he : (b-1)^m < r := lt_of_not_ge fun hx =>
    Nat.find_min h (by change b-1 < b; omega) hx
  refine ⟨b,low,hb,?_⟩
  calc
    _ ≤ (2*(b-1))^m := Nat.pow_le_pow_left (by omega) _
    _ = 2^m * (b-1)^m := Nat.mul_pow ..
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul hr' he.le

end LogRank.Rounds
