module

public import LogRank.RefineAllCompare

/-! The logarithmic cost of increasing the parameter by one is uniformly
bounded after division by the previous parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {q n : ℕ}

theorem base_step (n q : ℕ) :
    n*base q (n+1) ≤ (n+1)*base q n := by
  unfold base
  rcases le_total q (5000*(n+1)) with h|h
  · rw [max_eq_right h]
    exact (show n*(5000*(n+1)) = (n+1)*(5000*n) by ring).trans_le
      (Nat.mul_le_mul_left _ (le_max_right _ _))
  rw [max_eq_left h]
  exact Nat.mul_le_mul (by omega) (le_max_left _ _)

theorem drift (hn : 26 ≤ n) (q : ℕ) :
    (n:ℝ)*log (base q (n+1):ℝ) ≤ (n:ℝ)*log (base q n:ℝ)+1 := by
  have hp := base_pos (show 1 ≤ n by omega) q
  have hv := base_pos (show 1 ≤ n+1 by omega) q
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : (base q (n+1):ℝ)/base q n ≤ ((n:ℝ)+1)/n := by
    rw [div_le_div_iff₀ hp hx,mul_comm]
    exact_mod_cast (base_step n q)
  have hh := (log_le_sub_one_of_pos (div_pos hv hp)).trans (sub_le_sub ha le_rfl)
  rw [log_div hv.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hh
  linarith only [hh]

theorem next_log (hq : log (q:ℝ) = 96*log 2) (hn : 26 ≤ n) :
    log (base q (n+1):ℝ) + 2 ≤ 8/3*(n:ℝ) := by
  have hp : (26:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : 5000*(n+1) ≤ q
  · rw [show base q (n+1) = q from max_eq_left h,hq]
    linarith only [hp,log_two_lt_d9]
  have he : base q (n+1) = 5000*(n+1) := max_eq_right (by omega)
  have hl : log 5000 ≤ 13 * log 2 := by
    have ha := log_le_log (by norm_num : (0:ℝ) < 5000)
      (by norm_num : (5000:ℝ) ≤ 2^13)
    rwa [log_pow,Nat.cast_ofNat] at ha
  rw [he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    log_mul (by norm_num) (by positivity)]
  linarith only [hp,hl,log_two_lt_d9,log_le_sub_one_of_pos
    (by positivity : 0 < (n:ℝ)+1)]

set_option exponentiation.threshold 74000 in
theorem log_limit (hq : log (q:ℝ) = 96*log 2) (hp : 0 < q) (hn : 26 ≤ n) :
    log ((((base q (n+1))^(n+1):ℕ):ℝ)^72000+1) ≤
      72000*(n:ℝ)*(log (base q n:ℝ)+8/3) := by
  have hu : 1 ≤ (base q (n+1):ℝ) := by
    exact_mod_cast (hp.trans_le (show q ≤ base q (n+1) from le_max_left _ _) :
       0 < base q (n+1))
  have hs (x : ℝ) (hx : 1 ≤ x) : log (x+1) ≤ log 2+log x := by
    have hx' := zero_lt_one.trans_le hx
    rw [← log_mul (by norm_num) hx'.ne']
    exact log_le_log (by positivity) (by linarith only [hx])
  rw [Nat.cast_pow]
  apply (hs _ (one_le_pow₀ (one_le_pow₀ hu))).trans
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  linarith only [drift hn q,next_log hq hn,log_two_lt_d9]

end LogRank.Refine.All
