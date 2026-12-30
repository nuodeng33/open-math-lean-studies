module

public import LogRank.RolloverBase

/-! Control the change of base at consecutive capacities, including the full logarithmic correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

theorem shape_min (hj : 12000000 ≤ J) : 129+19*log 2 ≤ shape J := by
  have ht : 4*(2:ℝ)^19*log (4*2^19) ≤ 3*J := by
    rw [show 4*(2:ℝ)^19 = 2^21 by norm_num,log_pow]
    norm_num
    linarith only [hj,log_two_lt_d9]
  have h := log_le_log (by positivity)
    (ratio (by linarith only [hj]) _ (by positivity) ht)
  rw [log_pow,Nat.cast_ofNat] at h
  exact add_le_add le_rfl h

theorem shape_fit (hn : 40 ≤ n) (ha : 4 ≤ a)
    (hj : 12000000 ≤ J) (hr : (a:ℝ)*n^2*log (base (2^96) n:ℝ) ≤ J) :
    2*log (base (2^96) n:ℝ)+9 ≤ shape J := by
  rcases le_total (5000*n) (2^96) with h|h
  · rw [show base (2^96) n = 2^96 from max_eq_left h,log_base]
    linarith only [shape_min hj,log_two_lt_d9]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : log (4*(n:ℝ)^2) ≤ 2*log (base (2^96) n:ℝ) := by
    have he : (2:ℝ)*n ≤ base (2^96) n := by
      exact_mod_cast (show 2*n ≤ base (2^96) n from le_trans (by omega) (le_max_right _ _))
    rw [show 4*(n:ℝ)^2 = (2*n)^2 by ring,log_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) he) (by norm_num)
  have hq := base_log log_base (by positivity) n
  have hv := mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (4:ℝ) ≤ a)
    (mul_nonneg (sq_nonneg (n:ℝ))
      (by linarith only [hq,log_two_gt_d9] : 0 ≤ log (base (2^96) n:ℝ)))
  have ht : 4*(n:ℝ)^2*log (4*(n:ℝ)^2) ≤ 3*J := by
    linarith only [hr,hv,hj,mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]
  have hs := log_le_log (by positivity)
    (ratio (by linarith only [hj]) _ (by positivity) ht)
  rw [log_pow,Nat.cast_ofNat] at hs
  have hb := log_le_log (by norm_num : (0:ℝ) < 5000)
    (by norm_num : (5000:ℝ) ≤ 2^13)
  rw [log_pow,Nat.cast_ofNat] at hb
  rw [show base (2^96) n = 5000*n from max_eq_right h,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num) hn'.ne',shape]
  linarith only [hs,hb,log_two_lt_d9]

theorem drift_limit (hn : 40 ≤ n) (hb : 1 ≤ b) :
    log ((((base (2^96) (n+1))^(n+1):ℕ):ℝ)^b+1) ≤
      b*(n:ℝ)*(log (base (2^96) n:ℝ)+2) := by
  have hu : 1 ≤ (base (2^96) (n+1):ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2^96) (le_max_left _ _) :
      1 ≤ base (2^96) (n+1))
  have hs (x : ℝ) (hx : 1 ≤ x) : log (x+1) ≤ log 2+log x := by
    have hx' := zero_lt_one.trans_le hx
    rw [← log_mul (by norm_num) hx'.ne']
    exact log_le_log (by positivity) (by linarith only [hx])
  rw [Nat.cast_pow]
  apply (hs _ (one_le_pow₀ (one_le_pow₀ hu))).trans
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one]
  have hstep := drift (by omega : 26 ≤ n) (2^96)
  have hl := next_cap hn
  have hn' : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) b),hn',log_two_lt_d9]

end LogRank.Rollover
