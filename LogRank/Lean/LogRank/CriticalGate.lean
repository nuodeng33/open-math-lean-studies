module

public import LogRank.ParityDebit

/-! The real critical exponent of the gate is the logarithm of three to base two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real LogRankConjecture

def exponent := logb 2 3

theorem exp_bounds : 1 ≤ exponent ∧ exponent ≤ 2 := by
  unfold exponent
  constructor
  · apply (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num : (0:ℝ) < 3)).mpr
    norm_num
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num : (0:ℝ) < 3)).mpr
  norm_num

theorem critical_eq (n : ℕ) : ((2:ℝ)^n)^exponent = 3^n := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num),exponent,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

theorem critical_size (hn : 0 < n) (hh : k ≤ 40*n*2^n) (hl : n ≤ m) :
    (k:ℝ)^exponent ≤ 1600 * (m:ℝ)^(exponent-1) * ((n:ℝ)*3^n) := by
  have hc : 0 ≤ exponent := zero_le_one.trans exp_bounds.1
  have hk : (k:ℝ) ≤ 40*n*2^n := by exact_mod_cast hh
  apply (Real.rpow_le_rpow (by positivity) hk hc).trans
  rw [Real.mul_rpow (by positivity) (by positivity),critical_eq,
    Real.mul_rpow (by positivity) (by positivity)]
  have h₁ : (40:ℝ)^exponent ≤ 1600 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 40) exp_bounds.2).trans
    norm_num
  have h₂ : (n:ℝ)^exponent ≤ (m:ℝ)^(exponent-1)*n := by
    have h' := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ))
      (by exact_mod_cast hl : (n:ℝ) ≤ m) (sub_nonneg.mpr exp_bounds.1)
    have ht := mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ n)
    rwa [Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0),div_mul_cancel₀ _ (by positivity)] at ht
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by norm_num))
    (by positivity)).trans_eq (by ring)

end LogRank.ParityGrid
