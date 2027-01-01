module

public import LogRank.PaneScaleBudget

/-! Transfer the squared fixed-test threshold and the two exceptional proportions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneScale

open Real
open scoped Classical
variable {d g K r e a b m : ℕ} {N : ℝ}


theorem input_bound (hk : 0 < K) (hl : (K:ℝ)^2000 ≤ N) :
    4 / N^2 ≤ 4 / (K:ℝ)^4000 := by
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [show 4000 = 2000*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hl _

theorem input_tail (hl : (K:ℝ)^2000 ≤ N) :
    exp (-N^100) ≤ exp (-(K:ℝ)^200000) := by
  apply exp_le_exp.mpr
  rw [neg_le_neg_iff,show 200000 = 2000*100 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hl _

theorem output_bound (hk : 0 < K) (hl : (K:ℝ)^2000 ≤ N) (hu : N ≤ 2*(K:ℝ)^2000) :
    1 / (K:ℝ)^1200 ≤ 2 / N ^ ((3:ℝ)/5) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hl
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (Real.rpow_le_rpow hn.le hu (by norm_num : (0:ℝ) ≤ 3/5)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((2000:ℕ):ℝ)*(3/5) = ((1200:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (3:ℝ) / 5 ≤ 1)
  rw [Real.rpow_one] at ht
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem output_square (hk : 0 < K) (hl : (K:ℝ)^2000 ≤ N) (hu : N ≤ 2*(K:ℝ)^2000) :
    1 / (K:ℝ)^2400 ≤ (2 / N ^ ((3:ℝ)/5))^2 := by
  have h := pow_le_pow_left₀ (by positivity) (output_bound hk hl hu) 2
  rw [div_pow,one_pow,← pow_mul] at h
  exact h

theorem output_tail (hk : 2 ≤ K) (hl : (K:ℝ)^2000 ≤ N) (hu : N ≤ 2*(K:ℝ)^2000) :
    exp (-(K:ℝ)^6000) ≤ exp (-N^2) := by
  have hn : 0 ≤ N := le_trans (by positivity) hl
  have hb : 2 ≤ (K:ℝ) := by exact_mod_cast hk
  have hh : 2 ≤ (K:ℝ)^1000 := by
    apply hb.trans
    simpa only [pow_one] using pow_le_pow_right₀ (le_trans (by norm_num : (1:ℝ) ≤ 2) hb)
      (by decide : 1 ≤ 1000)
  apply exp_le_exp.mpr
  rw [neg_le_neg_iff]
  apply (pow_le_pow_left₀ hn hu 2).trans
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (K:ℝ)^2000 by positivity)) 2).trans
  rw [← pow_add,← pow_mul]

end LogRank.PaneScale
