module

public import LogRank.RefineAllDrift
public import LogRank.RefineAllShape

/-! The logarithmic correction covers the cost of passing from the last
attained rank cap to the next cap, including the rounding term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {q n : ℕ} {J : ℝ}

private theorem shape_base (hq : log (q:ℝ) = 96*log 2) (hn : 26 ≤ n)
    (hj : 129000000 ≤ J) (hr : 2878*(n:ℝ)^2*log (base q n:ℝ) ≤ J) :
    2*log (base q n:ℝ)+11 ≤ shape J := by
  rcases le_total (5000*n) q with h|h
  · rw [show base q n = q from max_eq_left h,hq]
    linarith only [shape_large (by linarith only [hj] : 116000000 ≤ J),log_two_lt_d9]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : log (4*(n:ℝ)^2) ≤ 2*log (base q n:ℝ) := by
    have he : (2:ℝ)*n ≤ base q n := by
      exact_mod_cast (show 2*n ≤ base q n from le_trans (by omega) (le_max_right _ _))
    rw [show 4*(n:ℝ)^2 = (2*n)^2 by ring,log_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) he) (by norm_num)
  have ht : 4*(n:ℝ)^2*log (4*(n:ℝ)^2) ≤ 3*J := by
    linarith only [hr,hj,mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]
  have hs := log_le_log (by positivity)
    (ratio (by linarith only [hj]) _ (by positivity) ht)
  rw [log_pow,Nat.cast_ofNat] at hs
  have hb := log_le_log (by norm_num : (0:ℝ) < 5000)
    (by norm_num : (5000:ℝ) ≤ 2^13)
  rw [log_pow,Nat.cast_ofNat] at hb
  rw [show base q n = 5000*n from max_eq_right h,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num) hn'.ne',shape]
  linarith only [hs,hb,log_two_lt_d9]

private theorem price_sharp {t x : ℝ} (hx : 64 ≤ x) (hs : 2*x+11 ≤ shape J)
    (hj : 129000000 ≤ J) (hr : 2878*t^2*x ≤ J) :
    72000*t*(x+8/3) ≤ 72000/√5756*√(J*shape J) := by
  have hp : 0 < J := by linarith only [hj]
  have hp' : 0 < shape J := by linarith only [hs,hx]
  have hh : 2*(x+8/3)^2 ≤ x*shape J := by
    linarith only [hx,mul_le_mul_of_nonneg_left hs (by linarith only [hx] : 0 ≤ x)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (72000 / √5756 : ℝ),leading_sq,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t),
    mul_le_mul_of_nonneg_right hr hp'.le]

set_option exponentiation.threshold 74000 in
theorem bound_sharp (hq : log (q:ℝ) = 96*log 2) (hp : 0 < q) (hn : 26 ≤ n)
    (hj : 129000000 ≤ J) (hr : 2878*(n:ℝ)^2*log (base q n:ℝ) ≤ J) :
    (((base q (n+1))^(n+1):ℕ):ℝ)^72000+1 ≤ exp (72000/√5756*√(J*shape J)) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  exact (log_limit hq hp hn).trans (price_sharp
    (by linarith only [base_log hq hp n,log_two_gt_d9]) (shape_base hq hn hj hr) hj hr)

end LogRank.Refine.All
