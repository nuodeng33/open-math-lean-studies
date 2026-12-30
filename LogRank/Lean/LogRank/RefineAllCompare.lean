module

public import LogRank.RefineAllCaps

/-! The constant part of the base requires a sharper estimate than
its part linear in the number of steps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine.All

open Real
variable {q n : ℕ} {J : ℝ}

theorem base_log (hq : log (q:ℝ) = 96*log 2) (hp : 0 < q) (n : ℕ) :
    96*log 2 ≤ log (base q n:ℝ) := by
  rw [← hq]
  exact log_le_log (by positivity) (Nat.cast_le.mpr (le_max_left _ _))

theorem compare (hq : log (q:ℝ) = 96*log 2) (hp : 0 < q) (hn : 26 ≤ n)
    (hj : 129000000 ≤ J) (hr : 2878*(n:ℝ)^2*log (base q n:ℝ) ≤ J) :
    458*log (base q (n+1):ℝ)^2 ≤ 1632*(log (base q n:ℝ)*log J) := by
  have hf := log_floor hj
  have hb := base_log hq hp n
  have hb' := base_log hq hp (n+1)
  have ha : 1 ≤ log (base q n:ℝ) := by linarith only [hb,log_two_gt_d9]
  have hu : 0 ≤ log (base q (n+1):ℝ) := by linarith only [hb',log_two_gt_d9]
  have hv : 0 ≤ log J := by linarith only [hf,log_two_gt_d9]
  by_cases h : 5000*(n+1) ≤ q
  · have he : base q (n+1) = q := max_eq_left h
    rw [he,hq]
    exact (show 458*(96*log 2)^2 ≤ 1632*(96*log 2*log J) by
      linarith only [mul_le_mul_of_nonneg_left hf
        (show 0 ≤ log 2 by linarith only [log_two_gt_d9])]).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hv) (by norm_num))
  have hx := base_pos (show 1 ≤ n+1 by omega) q
  have hy := base_pos (show 1 ≤ n by omega) q
  have h₁ := log_le_log hx (by exact_mod_cast (jump hn) :
    (base q (n+1):ℝ) ≤ 2*base q n)
  rw [log_mul (by norm_num) hy.ne'] at h₁
  have he : base q (n+1) = 5000*(n+1) := max_eq_right (by omega)
  have hc : base q (n+1) ≤ 2^14*n := by rw [he]; omega
  have h₂ := log_le_log hx
    (by exact_mod_cast hc : (base q (n+1):ℝ) ≤ 2^14*n)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h₂
  have hs : (n:ℝ)^2 ≤ J := by
    linarith only [hr,mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  have h₃ := log_le_log (by positivity : 0 < (n:ℝ)^2) hs
  rw [log_pow,Nat.cast_ofNat] at h₃
  have h₄ : log (base q (n+1):ℝ) ≤ 2*log (base q n:ℝ) :=
    by linarith only [h₁,hb,log_two_gt_d9]
  have h₅ : 2*log (base q (n+1):ℝ) ≤ 3*log J :=
    by linarith only [hf,h₂,h₃,log_two_gt_d9]
  linarith only [mul_le_mul h₄ h₅ (by linarith only [hu])
    (by linarith only [ha]),mul_nonneg (zero_le_one.trans ha) hv]

end LogRank.Refine.All
