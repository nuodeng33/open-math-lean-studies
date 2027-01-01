module

public import LogRank.FrostShrink

/-! An active set can lose at most one test for each exceptional position. The other positions pay for the entire regularization cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}


theorem cold_count (hd : 16 ≤ d) {j : ℕ} (hj : j ≤ a) :
    (2*d+4)*(d*a) + 4*a ≤ (2*d+12)*(d*a-j) := by
  have h : a ≤ d*a := Nat.le_mul_of_pos_left _ (by omega)
  apply le_trans _ (Nat.mul_le_mul_left (2*d+12) (Nat.sub_le_sub_left hj _))
  rw [Nat.mul_sub]
  have h' := Nat.mul_le_mul_right a hd
  rw [Nat.add_mul (2*d) 4,Nat.add_mul (2*d) 12,Nat.add_mul (2*d) 12,
    Nat.mul_assoc 2 d a]
  omega

theorem cold_cost (hd : 16 ≤ d) {j : ℕ} (hj : j ≤ a) (ht : 1 ≤ (t:ℝ)) (m : ℕ) :
    (2:ℝ)^m * (1/(t:ℝ)^(2*d+12))^(d*a-j) ≤
      ridge d t (d*a) * (2^(m+1) * (1/(t:ℝ)^(4*a))) := by
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le zero_lt_one ht
  rw [_root_.one_div_pow,← pow_mul]
  apply (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht (cold_count hd hj)))
      (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  rw [ridge,pow_succ (2:ℝ),pow_add]
  ring

theorem hot_cost {j : ℕ} (hj : a ≤ j) (ht : 1 ≤ (t:ℝ)) (m : ℕ) :
    (1/(t:ℝ)^4)^j ≤ 2^(m+1) * (1/(t:ℝ)^(4*a)) := by
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le zero_lt_one ht
  rw [_root_.one_div_pow,← pow_mul]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ ht (Nat.mul_le_mul_left 4 hj))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

end LogRank.Frost
