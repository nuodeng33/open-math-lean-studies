module

public import LogRank.PaneFlowCount

/-! Real power gaps and exceptional probabilities at the two stages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {k : ℝ} {a b c : ℕ}

theorem pos (hk : 1024 ≤ k) : 0 < k := by linarith only [hk]

theorem above (hk : 1024 ≤ k) (a : ℕ) : 1 ≤ k^a :=
  one_le_pow₀ (by linarith only [hk])

theorem gap (hk : 1024 ≤ k) (hab : a < b) : 1024 * k^a ≤ k^b := by
  have hp := pos hk
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ k^a)).trans
    ((pow_succ' k a).symm.trans_le
      (pow_le_pow_right₀ (by linarith only [hk]) hab))

theorem gap_one (hk : 1024 ≤ k) (ha : 0 < a) : 1024 ≤ k^a := by
  simpa using gap hk ha

theorem inv_gap (hk : 1024 ≤ k) (hab : a < b) :
    1024 * (1 / k^b) ≤ 1 / k^a := by
  have hp := pos hk
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact gap hk hab

theorem exp_small (hk : 1024 ≤ k) (hab : a < b) :
    exp (-(k^b)) ≤ 1 / k^a := by
  have hp := pos hk
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith only [Real.add_one_le_exp (k^b),gap hk hab,above hk a])

theorem exp_shift (hk : 1024 ≤ k) (hab : a < b) (hcb : c < b) :
    k^a * exp (-(k^b)) ≤ exp (-(k^c)) := by
  have hp := pos hk
  apply le_trans (mul_le_mul_of_nonneg_right
    (show k^a ≤ exp (k^a) by linarith only [add_one_le_exp (k^a)]) (exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith only [gap hk hab,gap hk hcb,above hk a,above hk c])

theorem exp_reduce (hk : 1024 ≤ k) (hab : a < b) (hcb : c < b) :
    exp (-(k^b)) ≤ exp (-(k^a)) * exp (-(k^c)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith only [gap hk hab,gap hk hcb,above hk a,above hk c])

theorem sum_charge {r : ℕ} (hk : 1024 ≤ k) (he : (r:ℝ) ≤ k)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2*k^r) :
    k^160000 * log (m+1) ≤ k^162000 := by
  have hp := pos hk
  have hu : m+1 ≤ 3*k^r := by linarith only [hm',above hk r]
  have hl := Real.log_le_log (show 0 < m+1 by linarith only [hm]) hu
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  have h₁ : (r:ℝ)*log k ≤ k*k :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (Nat.cast_nonneg r)).trans
      ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg r)).trans
        (mul_le_mul_of_nonneg_right he hp.le))
  have h₂ : log (m+1) ≤ k^2000 := by
    linarith only [hl,h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
      gap hk (by decide : 2 < 2000),above hk 2]
  rw [show 162000 = 160000 + 2000 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end LogRank.PaneFlow
