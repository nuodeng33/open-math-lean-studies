module

public import LogRank.FrostCold

/-! Two estimates per subset, with the exceptional input at precision t raised to q. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q a j t : ℕ}

theorem cold_count (hd : 16 ≤ d) (hq : q ≤ d) (hj : j ≤ a) :
    (2*d+4)*(d*a) + 4*q*a ≤ (2*d+12)*(d*a-j) := by
  apply le_trans _ (Nat.mul_le_mul_left (2*d+12) (Nat.sub_le_sub_left hj _))
  rw [Nat.mul_sub]
  have h₁ := Nat.mul_le_mul_right a hd
  have h₂ := Nat.mul_le_mul_right a hq
  rw [Nat.add_mul (2*d) 4,Nat.add_mul (2*d) 12,Nat.add_mul (2*d) 12,
    Nat.mul_assoc 2 d a, Nat.mul_assoc 4 q a]
  omega

theorem cold_cost (hd : 16 ≤ d) (hq : q ≤ d) (hj : j ≤ a) (ht : 1 ≤ (t:ℝ)) (m : ℕ) :
    (2:ℝ)^m * (1/(t:ℝ)^(2*d+12))^(d*a-j) ≤
      Frost.ridge d t (d*a) * (2^(m+1) * (1/(t:ℝ)^(4*q*a))) := by
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le zero_lt_one ht
  rw [_root_.one_div_pow,← pow_mul]
  apply (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ht (cold_count hd hq hj)))
      (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  rw [Frost.ridge,pow_succ (2:ℝ),pow_add]
  ring

theorem hot_cost (hj : a ≤ j) (ht : 1 ≤ (t:ℝ)) (m : ℕ) :
    (1/(t:ℝ)^(4*q))^j ≤ 2^(m+1) * (1/(t:ℝ)^(4*q*a)) := by
  have ht₀ : 0 < (t:ℝ) := lt_of_lt_of_le zero_lt_one ht
  rw [_root_.one_div_pow,← pow_mul]
  exact (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ ht (Nat.mul_le_mul_left (4*q) hj))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

end LogRank.Nacre
