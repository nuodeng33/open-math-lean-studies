module

public import RollingFourier.SupportStep
public import HundredWindow

@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real ActivationBudget
noncomputable section

/-- Complete asymptotic numerical verification for `canonical_step_v4` (Gap 1 elimination):
derives ALL numerical hypotheses (`hKL2`, `hL_pool`, `hq_ge`, `hq_le_n`, `h4qN`, `hN_theta`,
`hN_err`, `hN_ub`, `hT5`, `hT6`, `hT7`) uniformly from `n ≥ 2^10000` and `2^22 ≤ logTwo L_p`. -/
theorem asymp_step_numerics100 (n j win_N V_card q_prev : ℕ) (L_p Wold : ℝ)
    (hn : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ))
    (hL_pos : 0 < L_p) (hL_log : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo L_p)
    (hL_ub : L_p ≤ logTwo (n : ℝ))
    (hj : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * logTwo L_p + 1)
    (hW_win : let K_real := (n : ℝ) / logTwo (n : ℝ)
              let θ := thetaLevel K_real L_p Wold j
              let W_size := ⌊L_p * K_real / (100 * (j : ℝ) ^ 2)⌋₊
              θ * (W_size : ℝ) / 8 ≤ (win_N : ℝ) ∧ win_N ≤ W_size)
    (hV_card : V_card ≤ 2 * n ^ 4)
    (hq_prev : (n : ℝ) / logTwo (n : ℝ) ≤ (q_prev : ℝ) ∧ q_prev ≤ n) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let quota := poolSize K_real L_p j
    let θ := thetaLevel K_real L_p Wold j
    let D_old := (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)
    (2 : ℝ) ^ 20 ≤ L_p ∧
    L_p ^ 2 ≤ K_real ∧
    (2 : ℝ) ^ 28 ≤ L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) ∧
    (2 : ℝ) ^ 28 * K_real ≤ (quota : ℝ) ∧
    quota ≤ n ∧
    4 * quota ≤ win_N ∧
    (1 / 1600 : ℝ) * θ * L_p * K_real / (j : ℝ) ^ 2 ≤ (win_N : ℝ) ∧
    (2 : ℝ) ^ 16 * L_p ^ 4 ≤ (win_N : ℝ) ∧
    32 * L_p ^ 4 * (win_N : ℝ) ≤ (quota : ℝ) ^ 2 ∧
    Real.log (80 * (quota : ℝ) / (n : ℝ) ^ (-12 : ℝ) + 1) ≤
      (quota : ℝ) * ((n : ℝ) ^ (-9 / 20 : ℝ)) ^ 2 / 8 ∧
    Real.log (20 * (quota : ℝ) * (V_card : ℝ) + 1) ≤
      (1e-3 : ℝ) ^ 2 * (quota : ℝ) ^ 3 /
        (2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * quota) : ℝ) ^ 2) ∧
    Real.log (20 * (quota : ℝ) * (V_card : ℝ) + 1) ≤
      (quota : ℝ) * (1e-3 / (L_p * K_real)) ^ 2 / (2 * D_old ^ 2) := by
  intro K_real quota θ D_old
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hl1, hl2⟩ := log2_bounds
  -- Basic bounds on n, t = logTwo n, K_real, L_p
  set t : ℝ := logTwo (n : ℝ)
  have ht_ge : (10000 : ℝ) ≤ t := by
    dsimp only [t, logTwo]
    have h1 := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have hn_1_16 : (2 : ℝ) ^ (70 : ℕ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hn_ge10 : (100 : ℝ) ≤ (n : ℝ) :=
    (show (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 7 ≤ 10000)).trans hn)
  clear hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge10]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge10]
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hK_pos : 0 < K_real := div_pos hn_pos ht_pos
  have ht_le_n16 : t ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 := logTwo_le_rpow (n : ℝ) (1 / 16) hn_pos (by norm_num)
    have h2 : (1 / 32 : ℝ) ≤ (1 / 16 : ℝ) * Real.log 2 := by linarith only [hl1]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ)]
  have hK_ge_n1516 : (n : ℝ) ^ (15 / 16 : ℝ) / 32 ≤ K_real := by
    dsimp only [K_real]
    rw [div_le_div_iff₀ (by norm_num) ht_pos]
    have hmul : (n : ℝ) ^ (15 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have := mul_le_mul_of_nonneg_left ht_le_n16 (Real.rpow_nonneg hn_pos.le (15 / 16 : ℝ))
    linarith only [hmul, this]
  have hL_eq : L_p = (2 : ℝ) ^ (logTwo L_p) := by
    unfold logTwo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hL_pos]
  have hL_ge20 : (2 : ℝ) ^ (20 : ℕ) ≤ L_p := by
    rw [hL_eq, ← Real.rpow_natCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by norm_num) hL_log)
  have hL_ge2_100 : (2 : ℝ) ^ (100 : ℕ) ≤ L_p := by
    rw [hL_eq, ← Real.rpow_natCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by norm_num) hL_log)
  have hL_ge1 : 1 ≤ L_p := le_trans (by norm_num) hL_ge20
  have hlogL_pos : 0 < logTwo L_p := lt_of_lt_of_le (by positivity) hL_log
  -- 1. L_p ^ 2 ≤ K_real
  have hKL2 : L_p ^ 2 ≤ K_real := by
    have ht2 : L_p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hL_pos.le hL_ub 2
    have h1 : t ^ 2 ≤ 1024 * (n : ℝ) ^ (2 / 16 : ℝ) := by
      have h := pow_le_pow_left₀ ht_pos.le ht_le_n16 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
      have h32 : (32 : ℝ) ^ 2 = 1024 := by norm_num
      have h16 : (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 16 := by norm_num
      rwa [h32, h16] at h
    have h2 : 1024 * (n : ℝ) ^ (2 / 16 : ℝ) ≤ (n : ℝ) ^ (15 / 16 : ℝ) / 32 := by
      have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (2 / 16 : ℝ) * (n : ℝ) ^ (13 / 16 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hmul]
      have h13 : (32768 : ℝ) ≤ (n : ℝ) ^ (13 / 16 : ℝ) :=
        (show (32768 : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) by norm_num).trans
          (hn_1_16.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [h13, Real.rpow_pos_of_pos hn_pos (2 / 16 : ℝ)]
    linarith only [ht2, h1, h2, hK_ge_n1516]
  -- 2. hL_pool: 2^28 ≤ L_p^(1/(32 √j))
  have hL_pool : (2 : ℝ) ^ 28 ≤ L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) := by
    have h1 : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo L_p := hL_log
    have hj_le4 : (j : ℝ) ≤ 4 * logTwo L_p := by linarith only [hj_ub, h1]
    rw [hL_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsqrt_le : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (logTwo L_p) := by
      have h := Real.sqrt_le_sqrt hj_le4
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact h
    have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj)
    have hsqrtL_ge : (2 : ℝ) ^ (11 : ℕ) ≤ Real.sqrt (logTwo L_p) := by
      have h := Real.sqrt_le_sqrt h1
      rw [show (2 : ℝ) ^ (22 : ℕ) = ((2 : ℝ) ^ (11 : ℕ)) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)] at h
      exact h
    have hsq : logTwo L_p = Real.sqrt (logTwo L_p) * Real.sqrt (logTwo L_p) :=
      (Real.mul_self_sqrt hlogL_pos.le).symm
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have : ((28 : ℕ) : ℝ) * (32 * Real.sqrt (j : ℝ)) ≤ 28 * (32 * (2 * Real.sqrt (logTwo L_p))) := by
      push_cast; gcongr
    refine this.trans ?_
    conv_rhs => rw [hsq]
    have h1792 : (28 * (32 * 2) : ℝ) ≤ Real.sqrt (logTwo L_p) :=
      le_trans (by norm_num) hsqrtL_ge
    nlinarith only [h1792, Real.sqrt_nonneg (logTwo L_p)]
  -- 3. hq_ge & hq_le_n
  have hq_ge : (2 : ℝ) ^ 28 * K_real ≤ (quota : ℝ) := by
    have h1 : K_real * L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) ≤ (quota : ℝ) := Nat.le_ceil _
    nlinarith only [h1, hL_pool, hK_pos]
  have hq_le_2K : (quota : ℝ) ≤ 2 * K_real * L_p ^ (1 / 32 : ℝ) := by
    have h1 : (quota : ℝ) ≤ K_real * L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsqrt1 : 1 ≤ Real.sqrt (j : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hj
    have hexp : 1 / (32 * Real.sqrt (j : ℝ)) ≤ 1 / 32 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hsqrt1]
    have hrpow : L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) ≤ L_p ^ (1 / 32 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp
    have hK_ge1 : 1 ≤ K_real := by nlinarith only [hKL2, hL_ge20]
    have hL1 : 1 ≤ L_p ^ (1 / 32 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    nlinarith only [h1, hrpow, hK_ge1, hL1]
  have hq_le_n : quota ≤ n := by
    have hR : (quota : ℝ) ≤ (n : ℝ) := by
      have hL32 : L_p ^ (1 / 32 : ℝ) ≤ t / 2 := by
        have h1 : L_p ^ (1 / 32 : ℝ) ≤ L_p ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        have h2 : 2 * L_p ^ (1 / 2 : ℝ) ≤ L_p := by
          have hmul : L_p = L_p ^ (1 / 2 : ℝ) * L_p ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hL_pos]; norm_num
          have hge2 : 2 ≤ L_p ^ (1 / 2 : ℝ) := by
            have := Real.rpow_le_rpow (by positivity) hL_ge20 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at this
            refine le_trans ?_ this
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          nlinarith only [hmul, hge2, Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ)]
        linarith only [h1, h2, hL_ub]
      have hKn : K_real * t = (n : ℝ) := by
        change (n : ℝ) / t * t = (n : ℝ)
        exact div_mul_cancel₀ _ ht_pos.ne'
      nlinarith only [hq_le_2K, hL32, hKn, hK_pos]
    exact_mod_cast hR
  -- 4. Window size bounds: hN_theta, h4qN, hN_err, hN_ub
  set W_size := ⌊L_p * K_real / (100 * (j : ℝ) ^ 2)⌋₊
  have hθ_lb : L_p ^ (-1 / 12 : ℝ) ≤ θ := le_max_left _ _
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hθ_lb
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hlogL_le : logTwo L_p ≤ 16 * L_p ^ (1 / 8 : ℝ) := by
    have h1 := logTwo_le_rpow L_p (1 / 8) hL_pos (by norm_num)
    have h2 : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * Real.log 2 := by linarith only [hl1]
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, Real.rpow_pos_of_pos hL_pos (1 / 8 : ℝ)]
  have hj_le_L18 : (j : ℝ) ≤ 64 * L_p ^ (1 / 8 : ℝ) := by
    have h1 : (1 : ℝ) ≤ L_p ^ (1 / 8 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    linarith only [hj_ub, hlogL_le, h1]
  have hj2_le : (j : ℝ) ^ 2 ≤ 4096 * L_p ^ (1 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ hj_pos.le hj_le_L18 2
    rw [mul_pow, ← Real.rpow_natCast (L_p ^ (1 / 8 : ℝ)), ← Real.rpow_mul hL_pos.le] at h1
    have h64 : (64 : ℝ) ^ 2 = 4096 := by norm_num
    have h8 : (1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 4 := by norm_num
    rwa [h64, h8] at h1
  have hge2 : 2 ≤ L_p * K_real / (100 * (j : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : L_p = L_p ^ (1 / 4 : ℝ) * L_p ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL34 : (2 : ℝ) ^ (50 : ℕ) ≤ L_p ^ (3 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL_ge2_100 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      refine le_trans ?_ h
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hK_ge1 : 1 ≤ K_real := by nlinarith only [hKL2, hL_ge20]
    have hstep : 2 * (100 * (j : ℝ) ^ 2) ≤ 2 * (100 * (4096 * L_p ^ (1 / 4 : ℝ))) := by gcongr
    refine hstep.trans ?_
    have hconst : 2 * (100 * 4096 : ℝ) ≤ L_p ^ (3 / 4 : ℝ) := le_trans (by norm_num) hL34
    have hLK : L_p ≤ L_p * K_real := by nlinarith only [hL_pos, hK_ge1]
    have hpos14 : 0 ≤ L_p ^ (1 / 4 : ℝ) := Real.rpow_nonneg hL_pos.le _
    calc 2 * (100 * (4096 * L_p ^ (1 / 4 : ℝ)))
        = (2 * (100 * 4096 : ℝ)) * L_p ^ (1 / 4 : ℝ) := by ring
      _ ≤ L_p ^ (3 / 4 : ℝ) * L_p ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hconst hpos14
      _ = L_p ^ (1 / 4 : ℝ) * L_p ^ (3 / 4 : ℝ) := by ring
      _ = L_p := hmul.symm
      _ ≤ L_p * K_real := hLK
  have hN_theta : (1 / 1600 : ℝ) * θ * L_p * K_real / (j : ℝ) ^ 2 ≤ (win_N : ℝ) :=
    size_lower L_p K_real θ j hθ_pos hge2 hW_win.1
  have hN_lb_L : L_p ^ (2 / 3 : ℝ) * K_real / (1600 * 4096) ≤ (win_N : ℝ) := by
    have h1 : (1 / 1600 : ℝ) * L_p ^ (-1 / 12 : ℝ) * L_p * K_real / (4096 * L_p ^ (1 / 4 : ℝ)) ≤
        (1 / 1600 : ℝ) * θ * L_p * K_real / (j : ℝ) ^ 2 := by
      apply div_le_div₀ (by positivity)
      · gcongr
      · positivity
      · exact hj2_le
    refine le_trans ?_ (h1.trans hN_theta)
    have hpow : L_p ^ (-1 / 12 : ℝ) * L_p / L_p ^ (1 / 4 : ℝ) = L_p ^ (2 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
      conv_lhs => arg 1; arg 2; rw [show L_p = L_p ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
    have hrew : (1 / 1600 : ℝ) * L_p ^ (-1 / 12 : ℝ) * L_p * K_real / (4096 * L_p ^ (1 / 4 : ℝ)) =
        (L_p ^ (-1 / 12 : ℝ) * L_p / L_p ^ (1 / 4 : ℝ)) * K_real / (1600 * 4096) := by ring
    rw [hrew, hpow]
  have h4qN : 4 * quota ≤ win_N := by
    have hR : ((4 * quota : ℕ) : ℝ) ≤ (win_N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hmul : L_p ^ (2 / 3 : ℝ) = L_p ^ (1 / 32 : ℝ) * L_p ^ (61 / 96 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h61 : (8 * 1600 * 4096 : ℝ) ≤ L_p ^ (61 / 96 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL_ge2_100 (by norm_num : (0 : ℝ) ≤ 61 / 96)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
        have h2_60 : (8 * 1600 * 4096 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
        refine h2_60.trans (le_trans ?_ h)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hstep : 4 * (2 * K_real * L_p ^ (1 / 32 : ℝ)) ≤ L_p ^ (2 / 3 : ℝ) * K_real / (1600 * 4096) := by
        rw [hmul, le_div_iff₀ (by norm_num)]
        have hpos_kl : 0 ≤ K_real * L_p ^ (1 / 32 : ℝ) := by positivity
        nlinarith only [h61, hpos_kl]
      linarith only [hq_le_2K, hstep, hN_lb_L]
    exact_mod_cast hR
  have hN_err : (2 : ℝ) ^ 16 * L_p ^ 4 ≤ (win_N : ℝ) := by
    have hL4 : L_p ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hL_pos.le hL_ub 4
    have ht4 : t ^ 4 ≤ 32 ^ 4 * (n : ℝ) ^ (4 / 16 : ℝ) := by
      have h := pow_le_pow_left₀ ht_pos.le ht_le_n16 4
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
      have h16 : (1 / 16 : ℝ) * ((4 : ℕ) : ℝ) = 4 / 16 := by norm_num
      rwa [h16] at h
    have hL23 : (1 : ℝ) ≤ L_p ^ (2 / 3 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have hstep : (2 : ℝ) ^ 16 * (32 ^ 4 * (n : ℝ) ^ (4 / 16 : ℝ)) ≤
        ((n : ℝ) ^ (15 / 16 : ℝ) / 32) / (1600 * 4096) := by
      have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (4 / 16 : ℝ) * (n : ℝ) ^ (11 / 16 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hmul, le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
      have h11 : (2 : ℝ) ^ 16 * 32 ^ 4 * (1600 * 4096) * 32 ≤ (n : ℝ) ^ (11 / 16 : ℝ) :=
        (show (2 : ℝ) ^ 16 * 32 ^ 4 * (1600 * 4096) * 32 ≤ (2 : ℝ) ^ (70 : ℕ) by norm_num).trans
          (hn_1_16.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
      nlinarith only [h11, Real.rpow_pos_of_pos hn_pos (4 / 16 : ℝ)]
    have hK_N : K_real / (1600 * 4096) ≤ (win_N : ℝ) := by
      have : K_real / (1600 * 4096) ≤ L_p ^ (2 / 3 : ℝ) * K_real / (1600 * 4096) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith only [hL23, hK_pos]
      exact this.trans hN_lb_L
    linarith only [hL4, ht4, hstep, hK_ge_n1516, hK_N]
  have hN_ub : 32 * L_p ^ 4 * (win_N : ℝ) ≤ (quota : ℝ) ^ 2 := by
    have hwin_le : (win_N : ℝ) ≤ L_p * K_real := by
      have h1 : (win_N : ℝ) ≤ (W_size : ℝ) := Nat.cast_le.2 hW_win.2
      have h2 : (W_size : ℝ) ≤ L_p * K_real / (100 * (j : ℝ) ^ 2) := Nat.floor_le (by positivity)
      have h3 : (1 : ℝ) ≤ 100 * (j : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        nlinarith only [this]
      have h4 : L_p * K_real / (100 * (j : ℝ) ^ 2) ≤ L_p * K_real :=
        div_le_self (by positivity) h3
      exact h1.trans (h2.trans h4)
    have hL5 : 32 * L_p ^ 5 ≤ K_real := by
      have h1 : L_p ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ hL_pos.le hL_ub 5
      have ht5 : t ^ 5 ≤ 32 ^ 5 * (n : ℝ) ^ (5 / 16 : ℝ) := by
        have h := pow_le_pow_left₀ ht_pos.le ht_le_n16 5
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
        have h16 : (1 / 16 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 16 := by norm_num
        rwa [h16] at h
      have h2 : 32 * (32 ^ 5 * (n : ℝ) ^ (5 / 16 : ℝ)) ≤ (n : ℝ) ^ (15 / 16 : ℝ) / 32 := by
        have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (5 / 16 : ℝ) * (n : ℝ) ^ (10 / 16 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        rw [hmul, le_div_iff₀ (by norm_num)]
        have h10 : 32 * 32 ^ 5 * 32 ≤ (n : ℝ) ^ (10 / 16 : ℝ) :=
          (show (32 * 32 ^ 5 * 32 : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) by norm_num).trans
            (hn_1_16.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
        nlinarith only [h10, Real.rpow_pos_of_pos hn_pos (5 / 16 : ℝ)]
      linarith only [h1, ht5, h2, hK_ge_n1516]
    have hK_le_q : K_real ≤ (quota : ℝ) := by linarith only [hq_ge, hK_pos]
    have hK2_le_q2 : K_real ^ 2 ≤ (quota : ℝ) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le_q 2
    have hstep : 32 * L_p ^ 4 * (win_N : ℝ) ≤ (32 * L_p ^ 5) * K_real := by
      have : 32 * L_p ^ 4 * (win_N : ℝ) ≤ 32 * L_p ^ 4 * (L_p * K_real) := by gcongr
      linarith only [this]
    have hstep2 : (32 * L_p ^ 5) * K_real ≤ K_real ^ 2 := by nlinarith only [hL5, hK_pos]
    linarith only [hstep, hstep2, hK2_le_q2]
  -- 5. hT5: log (80 * quota / n^(-12) + 1) ≤ quota * (n^(-9/20))^2 / 8
  have hT5 : Real.log (80 * (quota : ℝ) / (n : ℝ) ^ (-12 : ℝ) + 1) ≤
      (quota : ℝ) * ((n : ℝ) ^ (-9 / 20 : ℝ)) ^ 2 / 8 := by
    have hq_le_nR : (quota : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hq_le_n
    have hdiv_eq : 80 * (quota : ℝ) / (n : ℝ) ^ (-12 : ℝ) = 80 * (quota : ℝ) * (n : ℝ) ^ (12 : ℕ) := by
      rw [div_eq_mul_inv, show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          inv_inv, Real.rpow_natCast]
    have harg_le : 80 * (quota : ℝ) / (n : ℝ) ^ (-12 : ℝ) + 1 ≤ (n : ℝ) ^ (16 : ℕ) := by
      rw [hdiv_eq]
      have h1 : 80 * (quota : ℝ) * (n : ℝ) ^ (12 : ℕ) ≤ 80 * (n : ℝ) ^ (13 : ℕ) := by
        have : (n : ℝ) ^ (13 : ℕ) = (n : ℝ) * (n : ℝ) ^ (12 : ℕ) := by ring
        rw [this]; nlinarith only [hq_le_nR, show (0 : ℝ) ≤ (n : ℝ) ^ (12 : ℕ) by positivity]
      have h2 : 80 * (n : ℝ) ^ (13 : ℕ) + 1 ≤ (n : ℝ) ^ (16 : ℕ) := by
        have h3 : (n : ℝ) ^ (16 : ℕ) = (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (13 : ℕ) := by ring
        have hn3 : (100 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) :=
          (show (100 : ℝ) ≤ (100 : ℝ) ^ (3 : ℕ) by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) hn_ge10 3)
        have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ (13 : ℕ) := one_le_pow₀ hn_ge1
        rw [h3]; nlinarith only [hn3, hn13]
      linarith only [h1, h2]
    have hlhs : Real.log (80 * (quota : ℝ) / (n : ℝ) ^ (-12 : ℝ) + 1) ≤ 16 * t := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_pow] at h1
      have hlog_le_t : Real.log (n : ℝ) ≤ t := by
        dsimp only [t, logTwo]
        rw [le_div_iff₀ hlog2]
        nlinarith only [hl2, Real.log_nonneg hn_ge1]
      push_cast at h1; linarith only [h1, hlog_le_t]
    have hpow9 : ((n : ℝ) ^ (-9 / 20 : ℝ)) ^ 2 = (n : ℝ) ^ (-9 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hpow9]
    have hK_le_q : K_real ≤ (quota : ℝ) := by linarith only [hq_ge, hK_pos]
    have hrhs_ge : (n : ℝ) ^ (1 / 10 : ℝ) / (8 * t) ≤ (quota : ℝ) * (n : ℝ) ^ (-9 / 10 : ℝ) / 8 := by
      have h1 : K_real * (n : ℝ) ^ (-9 / 10 : ℝ) / 8 ≤ (quota : ℝ) * (n : ℝ) ^ (-9 / 10 : ℝ) / 8 := by
        gcongr
      refine le_trans ?_ h1
      dsimp only [K_real]
      have hmul : (n : ℝ) * (n : ℝ) ^ (-9 / 10 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) := by
        conv_lhs => arg 1; rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
        rw [← Real.rpow_add hn_pos]; norm_num
      have : (n : ℝ) / t * (n : ℝ) ^ (-9 / 10 : ℝ) / 8 = ((n : ℝ) * (n : ℝ) ^ (-9 / 10 : ℝ)) / (8 * t) := by ring
      rw [this, hmul]
    refine hlhs.trans (le_trans ?_ hrhs_ge)
    -- 16 * t ≤ n^(1/10) / (8 * t) ↔ 128 * t^2 ≤ n^(1/10)
    rw [le_div_iff₀ (by positivity)]
    have h1 : t ^ 2 ≤ 1024 * (n : ℝ) ^ (2 / 16 : ℝ) := by
      have h := pow_le_pow_left₀ ht_pos.le ht_le_n16 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
      have h32 : (32 : ℝ) ^ 2 = 1024 := by norm_num
      have h16 : (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 16 := by norm_num
      rwa [h32, h16] at h
    -- Wait: 2/16 = 1/8 > 1/10! Use `t ≤ 64 * n^(1/32)` instead!
    have ht_le_n32 : t ≤ 64 * (n : ℝ) ^ (1 / 32 : ℝ) := by
      have h := logTwo_le_rpow (n : ℝ) (1 / 32) hn_pos (by norm_num)
      have h2 : (1 / 64 : ℝ) ≤ (1 / 32 : ℝ) * Real.log 2 := by linarith only [hl1]
      refine h.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 32 : ℝ)]
    have ht2_32 : t ^ 2 ≤ 4096 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h := pow_le_pow_left₀ ht_pos.le ht_le_n32 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 32 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
      have h64 : (64 : ℝ) ^ 2 = 4096 := by norm_num
      have h32 : (1 / 32 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 16 := by norm_num
      rwa [h64, h32] at h
    have h128 : 16 * t * (8 * t) = 128 * t ^ 2 := by ring
    rw [h128]
    have hmul : (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (3 / 80 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hmul]
    have h380 : (128 * 4096 : ℝ) ≤ (n : ℝ) ^ (3 / 80 : ℝ) := by
      have h1_32 : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (n : ℝ) ^ (3 / 80 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have h1_32_lb : (2 : ℝ) ^ (35 : ℕ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hn_1_16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul hn_pos.le] at h
        have h300 : ((70 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((35 : ℕ) : ℝ) := by norm_num
        have h32 : (1 / 16 : ℝ) * (1 / 2 : ℝ) = 1 / 32 := by norm_num
        rw [h300, h32, Real.rpow_natCast] at h
        exact h
      exact (show (128 * 4096 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) by norm_num).trans (h1_32_lb.trans h1_32)
    nlinarith only [ht2_32, h380, Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ)]
  -- Shared bound for hT6 & hT7: log (20 * quota * V_card + 1) ≤ 7 * t and canonBMult (2*m) ≤ 3 * t
  have hlogV_le : Real.log (20 * (quota : ℝ) * (V_card : ℝ) + 1) ≤ 7 * t := by
    have hq_le_nR : (quota : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hq_le_n
    have hV_le_nR : (V_card : ℝ) ≤ 2 * (n : ℝ) ^ (4 : ℕ) := by exact_mod_cast hV_card
    have harg_le : 20 * (quota : ℝ) * (V_card : ℝ) + 1 ≤ (n : ℝ) ^ (7 : ℕ) := by
      have h1 : 20 * (quota : ℝ) * (V_card : ℝ) ≤ 40 * (n : ℝ) ^ (5 : ℕ) := by
        have : (n : ℝ) ^ (5 : ℕ) = (n : ℝ) * (n : ℝ) ^ (4 : ℕ) := by ring
        rw [this]
        have : 20 * (quota : ℝ) * (V_card : ℝ) ≤ 20 * (n : ℝ) * (2 * (n : ℝ) ^ (4 : ℕ)) := by gcongr
        linarith only [this]
      have h2 : 40 * (n : ℝ) ^ (5 : ℕ) + 1 ≤ (n : ℝ) ^ (7 : ℕ) := by
        have h3 : (n : ℝ) ^ (7 : ℕ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (5 : ℕ) := by ring
        have hn2 : (100 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn_ge10]
        have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := one_le_pow₀ hn_ge1
        rw [h3]; nlinarith only [hn2, hn5]
      linarith only [h1, h2]
    have h1 := Real.log_le_log (by positivity) harg_le
    rw [Real.log_pow] at h1
    have hlog_le_t : Real.log (n : ℝ) ≤ t := by
      dsimp only [t, logTwo]; rw [le_div_iff₀ hlog2]
      nlinarith only [hl2, Real.log_nonneg hn_ge1]
    push_cast at h1; linarith only [h1, hlog_le_t]
  have hbmult_le : ∀ m : ℕ, m ≤ n → (canonBMult (2 * m) : ℝ) ≤ 3 * t := by
    intro m hm
    unfold canonBMult
    rw [Nat.cast_max, Nat.cast_ofNat]
    apply max_le (by linarith only [ht_ge])
    have harg : 10 * ((2 * m : ℕ) : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hmR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hm
      have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [h2m]; nlinarith only [hmR, hn_ge10]
    have hlog_le : Real.log (10 * ((2 * m : ℕ) : ℝ) + 1) / Real.log 2 ≤ 2 * t := by
      have h := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at h
      have hdiv := div_le_div_of_nonneg_right h hlog2.le
      dsimp only [t, logTwo]
      push_cast at hdiv
      rw [mul_div_assoc] at hdiv
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hdiv
    have hge1_m : (1 : ℝ) ≤ 10 * ((2 * m : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [this]
    have hceil := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hge1_m) hlog2.le)).le
    linarith only [hceil, hlog_le, ht_ge]
  -- Shared bound: 7 * t ≤ (1e-3)^2 * K_real / (18 * t^4)
  have hshared_K : 7 * t ≤ (1e-3 : ℝ) ^ 2 * K_real / (18 * t ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have ht5 : t ^ 5 ≤ 32 ^ 5 * (n : ℝ) ^ (5 / 16 : ℝ) := by
      have h := pow_le_pow_left₀ ht_pos.le ht_le_n16 5
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)), ← Real.rpow_mul hn_pos.le] at h
      have h16 : (1 / 16 : ℝ) * ((5 : ℕ) : ℝ) = 5 / 16 := by norm_num
      rwa [h16] at h
    have hmul : (n : ℝ) ^ (15 / 16 : ℝ) = (n : ℝ) ^ (5 / 16 : ℝ) * (n : ℝ) ^ (10 / 16 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h10 : 126 * 32 ^ 5 * 32 * 1000000 ≤ (n : ℝ) ^ (10 / 16 : ℝ) :=
      (show (126 * 32 ^ 5 * 32 * 1000000 : ℝ) ≤ (2 : ℝ) ^ (70 : ℕ) by norm_num).trans
        (hn_1_16.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)))
    have hstep : 126 * t ^ 5 ≤ (1e-3 : ℝ) ^ 2 * ((n : ℝ) ^ (15 / 16 : ℝ) / 32) := by
      rw [hmul]
      nlinarith only [ht5, h10, Real.rpow_pos_of_pos hn_pos (5 / 16 : ℝ)]
    have hrew : 7 * t * (18 * t ^ 4) = 126 * t ^ 5 := by ring
    rw [hrew]
    have hK_step : (1e-3 : ℝ) ^ 2 * ((n : ℝ) ^ (15 / 16 : ℝ) / 32) ≤ (1e-3 : ℝ) ^ 2 * K_real := by
      gcongr
    linarith only [hstep, hK_step]
  -- 6. hT6
  have hT6 : Real.log (20 * (quota : ℝ) * (V_card : ℝ) + 1) ≤
      (1e-3 : ℝ) ^ 2 * (quota : ℝ) ^ 3 /
        (2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * quota) : ℝ) ^ 2) := by
    refine hlogV_le.trans (hshared_K.trans ?_)
    have hK_le_q : K_real ≤ (quota : ℝ) := by linarith only [hq_ge, hK_pos]
    have hq3 : K_real ^ 3 ≤ (quota : ℝ) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le_q 3
    have hb_q : (canonBMult (2 * quota) : ℝ) ^ 2 ≤ (3 * t) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hbmult_le quota hq_le_n) 2
    have hL2 : L_p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hL_pos.le hL_ub 2
    have hden : 2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * quota) : ℝ) ^ 2 ≤
        18 * t ^ 4 * K_real ^ 2 := by
      have h1 : 2 * L_p ^ 2 * K_real ^ 2 * (canonBMult (2 * quota) : ℝ) ^ 2 ≤
          2 * t ^ 2 * K_real ^ 2 * (3 * t) ^ 2 := by gcongr
      linarith only [h1]
    have hb_pos : 0 < (canonBMult (2 * quota) : ℝ) := Nat.cast_pos.2 (canonBMult_pos _)
    have hnum : (1e-3 : ℝ) ^ 2 * K_real ^ 3 ≤ (1e-3 : ℝ) ^ 2 * (quota : ℝ) ^ 3 := by gcongr
    have h1 : (1e-3 : ℝ) ^ 2 * K_real / (18 * t ^ 4) =
        (1e-3 : ℝ) ^ 2 * K_real ^ 3 / (18 * t ^ 4 * K_real ^ 2) := by
      field_simp [hK_pos.ne']
    rw [h1]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  -- 7. hT7
  have hT7 : Real.log (20 * (quota : ℝ) * (V_card : ℝ) + 1) ≤
      (quota : ℝ) * (1e-3 / (L_p * K_real)) ^ 2 / (2 * D_old ^ 2) := by
    refine hlogV_le.trans (hshared_K.trans ?_)
    have hK_le_q : K_real ≤ (quota : ℝ) := by linarith only [hq_ge, hK_pos]
    have hqp_pos : 0 < (q_prev : ℝ) := lt_of_lt_of_le hK_pos hq_prev.1
    have hb_prev : (canonBMult (2 * q_prev) : ℝ) ≤ 3 * t := hbmult_le q_prev hq_prev.2
    have hD_le : D_old ≤ 3 * t / K_real := by
      dsimp only [D_old]
      exact div_le_div₀ (by positivity) hb_prev hK_pos hq_prev.1
    have hD_pos : 0 < D_old := by
      dsimp only [D_old]; have := canonBMult_pos (2 * q_prev); positivity
    have hD2 : D_old ^ 2 ≤ (3 * t / K_real) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le 2
    have hL2 : L_p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hL_pos.le hL_ub 2
    have hrew : (quota : ℝ) * (1e-3 / (L_p * K_real)) ^ 2 / (2 * D_old ^ 2) =
        (1e-3 : ℝ) ^ 2 * (quota : ℝ) / (2 * L_p ^ 2 * (K_real ^ 2 * D_old ^ 2)) := by
      field_simp [hL_pos.ne', hK_pos.ne', hD_pos.ne']
    rw [hrew]
    have hKD2 : K_real ^ 2 * D_old ^ 2 ≤ 9 * t ^ 2 := by
      have h1 : K_real ^ 2 * D_old ^ 2 ≤ K_real ^ 2 * (3 * t / K_real) ^ 2 := by gcongr
      have h2 : K_real ^ 2 * (3 * t / K_real) ^ 2 = 9 * t ^ 2 := by field_simp [hK_pos.ne']; ring
      linarith only [h1, h2]
    have hden : 2 * L_p ^ 2 * (K_real ^ 2 * D_old ^ 2) ≤ 18 * t ^ 4 := by
      have h1 : 2 * L_p ^ 2 * (K_real ^ 2 * D_old ^ 2) ≤ 2 * t ^ 2 * (9 * t ^ 2) := by gcongr
      linarith only [h1]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
  exact ⟨hL_ge20, hKL2, hL_pool, hq_ge, hq_le_n, h4qN, hN_theta, hN_err, hN_ub, hT5, hT6, hT7⟩

end
end MultiplicationBudget.RollingFourier.Printed100
