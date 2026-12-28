module

public import LogRank.ShiftSample
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! An estimate that keeps the degree in the denominator of the base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


theorem weighted_bits (hd : d ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (bits k d:ℝ) * t^d ≤ (t+1)^k := by
  rw [bits,Nat.cast_sum,Finset.sum_mul,add_pow]
  apply le_trans (b := ∑ i ∈ range (d+1), t^i * 1^(k-i) * (k.choose i:ℝ))
  · refine sum_le_sum fun i hi => ?_
    rw [one_pow,mul_one,mul_comm (k.choose i:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht ht' (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hd))
    (fun i _ _ => by positivity)

/-- A bound with an absolute constant in the base even when d grows. -/
theorem entropy_bits (hd : d ≤ k) : bits k d * d^d ≤ (3*k)^d := by
  by_cases hk : k = 0
  · have : d = 0 := by omega
    simp [this,no_changes]
  have hk' : (0:ℝ) < k := by positivity
  have hs := weighted_bits hd (t := (d:ℝ)/k) (by positivity)
    (by rw [div_le_iff₀ hk',one_mul];exact_mod_cast hd)
  have he : (bits k d:ℝ) * ((d:ℝ)/k)^d ≤ 3^d := by
    apply hs.trans
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((d:ℝ)/k)) k).trans
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hk'.ne',
      show (d:ℝ) = d * (1:ℝ) by rw [mul_one],Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^d),← mul_pow] at he
  exact_mod_cast he

end LogRank.Translates
