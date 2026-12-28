module

public import LogRank.ParityCritical

/-! Compare to the real exponents and additive slack of the original conjecture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open Real Filter LogRankConjecture
variable {A c : ℝ}

theorem small_growth (h : c < exponent) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^2*((2:ℝ)^c)^n < (3:ℝ)^n := by
  have hl : (1:ℝ) < 3 / 2^c :=
    (one_lt_div (by positivity)).mpr
      ((Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) (by norm_num)).mp h)
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 2 hl).const_mul A
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  change A*((n:ℝ)^2/(3/2^c)^n) < 1 at hn
  rwa [div_pow,← mul_div_assoc,div_lt_one (by positivity),lt_div_iff₀ (by positivity)] at hn

theorem height_growth (hc : 0 < c) (h : c < exponent) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A*(H (table n):ℝ)^c < (3:ℝ)^n := by
  filter_upwards [eventually_ge_atTop 1,small_growth h (A*1600)] with n hn he
  have hl : (H (table n):ℝ) ≤ 40*n*2^n := by exact_mod_cast actual_upper hn
  have h₁ : (1:ℝ) ≤ 40*n := by exact_mod_cast (show 1 ≤ 40*n by omega)
  have hu := (Real.rpow_le_rpow (by positivity) hl hc.le)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n:ℝ) c,Real.rpow_mul_natCast (by norm_num)] at hu
  have h₂ : (40*(n:ℝ))^c ≤ 1600*(n:ℝ)^2 := by
    apply (Real.rpow_le_rpow_of_exponent_le h₁ (h.le.trans exp_bounds.2)).trans
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_of_eq (by ring)
  apply lt_of_le_of_lt _ he
  apply le_trans (mul_le_mul_of_nonneg_left hu hA.le)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (by positivity : (0:ℝ) ≤ ((2:ℝ)^c)^n)) hA.le).trans_eq (by ring)

end LogRank.ParityGrid
