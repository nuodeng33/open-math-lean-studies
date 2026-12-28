module

public import RollingFourier.GlobalAccounting
public import RollingFourier.TerminalRetained
public import RollingFourier.AsymptoticNumerics
public import Specialization.Main
public import TaperedConstruction.Main

@[expose] public section

namespace MultiplicationBudget.RollingFourier
open Finset Filter CutRanks Variations Specialization ProjectiveSections SecondTerm AlgebraicBoundary ActivationBudget
open scoped BigOperators
noncomputable section

private lemma logTwo_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le

private lemma logTwo_half {x : ℝ} (hx : 0 < x) : logTwo (x / 2) = logTwo x - 1 := by
  unfold logTwo
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0), sub_div, div_self hlog2]

private lemma logTwo_sq_le_self {x : ℝ} (hx : (10000 : ℝ) ≤ x) : (logTwo x) ^ 2 ≤ x := by
  have hx_pos : 0 < x := by linarith
  have h1 : logTwo x ≤ 8 * x ^ (1 / 4 : ℝ) := by
    have ha := logTwo_le_rpow x (1 / 4) hx_pos (by norm_num)
    have ⟨hl1, _⟩ := log2_bounds
    have hb : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith only [hl1]
    have hc : x ^ (1 / 4 : ℝ) / ((1 / 4 : ℝ) * Real.log 2) ≤ 8 * x ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hb, Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ)]
    exact ha.trans hc
  have hlog_nn : 0 ≤ logTwo x := by
    unfold logTwo
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  have hsq : (logTwo x) ^ 2 ≤ 64 * x ^ (1 / 2 : ℝ) := by
    have h2 := pow_le_pow_left₀ hlog_nn h1 2
    have h3 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [sq, ← Real.rpow_add hx_pos]; norm_num
    nlinarith only [h2, h3]
  have h64 : (64 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by norm_num) (show (4096 : ℝ) ≤ x by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4096 : (4096 : ℝ) ^ (1 / 2 : ℝ) = 64 := by
      rw [show (4096 : ℝ) = (64 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    linarith only [h2, h4096]
  have hmul : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  nlinarith only [hsq, h64, hmul, Real.rpow_pos_of_pos hx_pos (1 / 2 : ℝ)]

/-- Unconditional Chapter 5 second-order rational obstructions (`SECOND-TERM.md` §§1–5):
every exact-degree stratum above `m^2 - m^2 / (log₂ m + log₂ log₂ m) + C * m^2 / (log₂ m)^2`
admits a nonzero rational polynomial identity vanishing on all exact-degree outputs. -/
theorem chapter5_rational_obstructions : SecondTerm.RationalObstructions := by
  obtain ⟨N₀_term, S₀_term, hN_term_256, hS_term_120, hterm_params⟩ := asymp_terminal_params
  set N₀_all : ℝ := max (max N₀_global N₀_term) ((2 : ℝ) ^ (10000 : ℕ))
  set S₀_all : ℝ := max (max (max S₀_global S₀_term) S₀_sched) ((2 : ℝ) ^ (410 : ℕ))
  have hS₀_ge16 : (16 : ℝ) ≤ S₀_all :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ))
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 4 ≤ 410))) (le_max_right _ _)
  have hS₀_pos : 0 < S₀_all := by linarith only [hS₀_ge16]
  set C : ℝ := 32 * S₀_all + 10
  have hC_pos : 0 < C := by dsimp only [C]; linarith only [hS₀_pos]
  set M₀ : ℕ := ⌈max (2 * N₀_all) ((2 : ℝ) ^ (10000 : ℕ))⌉₊
  refine ⟨C, Filter.eventually_atTop.2 ⟨M₀, fun m hm r hr_gt => ?_⟩⟩
  by_contra hnone
  have hno : AlgebraicBoundary.NoIdentity m r := by
    intro q hvan
    by_contra hq
    exact hnone ⟨q, hq, hvan⟩
  obtain ⟨K_f, _, _, P, n, p, hn_le_m, valid, _, _, _, hr_charges, game, _⟩ :=
    Specialization.necessary hno
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_r : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
  have hm_ge_2N : 2 * N₀_all ≤ (m : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans hm_r)
  have hm_ge_pow : (2 : ℝ) ^ (10000 : ℕ) ≤ (m : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans hm_r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_pow
  have hTm_eq : SecondTerm.T m = logTwo (m : ℝ) := rfl
  have hVm_eq : SecondTerm.V m = logTwo (SecondTerm.T m) := rfl
  have hTm_ge : (10000 : ℝ) ≤ SecondTerm.T m := by
    rw [hTm_eq]; unfold logTwo
    have h1 := Real.log_le_log (by positivity) hm_ge_pow
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have hTm_pos : 0 < SecondTerm.T m := by linarith only [hTm_ge]
  have hVm_nn : 0 ≤ SecondTerm.V m := by
    rw [hVm_eq]; unfold logTwo
    exact div_nonneg (Real.log_nonneg (by linarith only [hTm_ge])) hlog2.le
  have hTV_ge : (10000 : ℝ) ≤ SecondTerm.T m + SecondTerm.V m := by linarith only [hTm_ge, hVm_nn]
  have hr_budget : r + ∑ j ∈ range n, P.loss ⊤ j ≤ CutRanks.totalCost n := hr_charges
  have hr_le_tc : r ≤ CutRanks.totalCost n := by omega
  have hr_le_tc_r : (r : ℝ) ≤ (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1 := by
    have : (r : ℝ) ≤ (CutRanks.totalCost n : ℝ) := by exact_mod_cast hr_le_tc
    unfold CutRanks.totalCost at this; push_cast at this; exact this
  -- 1. Show m / 2 ≤ n so n ≥ N₀_all
  have hm_half_le_n : (m : ℝ) / 2 ≤ (n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlead_le : SecondTerm.leading m ≤ (m : ℝ) ^ 2 / 10000 := by
      unfold SecondTerm.leading
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hTV_ge
    have hscale_nn : 0 ≤ SecondTerm.scale m := by unfold SecondTerm.scale; positivity
    have hr_lb : (m : ℝ) ^ 2 / 2 < (r : ℝ) := by
      nlinarith only [hr_gt, hlead_le, hscale_nn, hC_pos, hm_pos]
    have hm_ge100 : (100 : ℝ) ≤ (m : ℝ) :=
      (le_trans (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 7 ≤ 10000))).trans hm_ge_pow
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hr_lb, hr_le_tc_r, hlt, hm_ge100, hn_nn]
  have hn_all : N₀_all ≤ (n : ℝ) := by linarith only [hm_ge_2N, hm_half_le_n]
  have hn_global : N₀_global ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_all
  have hn_term : N₀_term ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hn_all
  have hn_sched : N₀_sched ≤ (n : ℝ) := N₀_global_ge_sched.trans hn_global
  have hn_10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := (le_max_right _ _).trans hn_all
  have hn_256 : (2 : ℝ) ^ (256 : ℕ) ≤ (n : ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 256 ≤ 10000)).trans hn_10000
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_10000
  have hn_le_m_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn_le_m
  -- 2. Establish logTwo bounds for n and lower bound a_n ≥ 16 * S₀_all
  set t_n : ℝ := logTwo (n : ℝ)
  set v_n : ℝ := logTwo t_n
  set K_n : ℝ := (n : ℝ) / t_n
  have htn_ge : (10000 : ℝ) ≤ t_n := by
    dsimp only [t_n]; unfold logTwo
    have h1 := Real.log_le_log (by positivity) hn_10000
    rw [Real.log_pow] at h1
    exact (le_div_iff₀ hlog2).2 (by simpa [mul_comm] using h1)
  have htn_pos : 0 < t_n := by linarith only [htn_ge]
  have hvn_nn : 0 ≤ v_n := by
    dsimp only [v_n]; unfold logTwo
    exact div_nonneg (Real.log_nonneg (by linarith only [htn_ge])) hlog2.le
  have hKn_pos : 0 < K_n := div_pos hn_pos htn_pos
  have htn_le_Tm : t_n ≤ SecondTerm.T m := logTwo_mono hn_pos hn_le_m_r
  have hvn_le_Vm : v_n ≤ SecondTerm.V m := logTwo_mono htn_pos htn_le_Tm
  have htn_ge_Tm1 : SecondTerm.T m - 1 ≤ t_n := by
    rw [hTm_eq, ← logTwo_half hm_pos]
    exact logTwo_mono (by positivity) hm_half_le_n
  have hratio_ge : (3 / 4 : ℝ) ≤ t_n / SecondTerm.T m := by
    rw [le_div_iff₀ hTm_pos]; linarith only [htn_ge_Tm1, hTm_ge]
  have hratio_sq : (1 / 2 : ℝ) ≤ (t_n / SecondTerm.T m) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num) hratio_ge 2
    linarith only [h1]
  have htn2_le_n5 : 5 * t_n ^ 2 ≤ (n : ℝ) := by
    have h1 : t_n ≤ 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have ha := logTwo_le_rpow (n : ℝ) (1 / 4) hn_pos (by norm_num)
      have ⟨hl1, _⟩ := log2_bounds
      have hb : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith only [hl1]
      exact ha.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [hb, Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)]))
    have hsq : t_n ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 := pow_le_pow_left₀ htn_pos.le h1 2
      have h3 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [sq, ← Real.rpow_add hn_pos]; norm_num
      nlinarith only [h2, h3]
    have hn_half : (1280 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) hn_256 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((256 : ℕ) : ℝ) * (1 / 2) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      exact le_trans (by norm_num) h2
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith only [hsq, hn_half, hmul, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
  have ha_lo : 16 * S₀_all ≤ t_n - v_n - ((CutRanks.totalCost n - r : ℕ) : ℝ) / K_n ^ 2 := by
    have hE_eq : ((CutRanks.totalCost n - r : ℕ) : ℝ) = (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub hr_le_tc]; unfold CutRanks.totalCost; push_cast; ring
    have hE_lt : ((CutRanks.totalCost n - r : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 / (SecondTerm.T m + SecondTerm.V m) -
        C * ((n : ℝ) ^ 2 / (SecondTerm.T m) ^ 2) + (4 * (n : ℝ) + 1) := by
      have hdiff_nn : 0 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith only [hn_le_m_r, hn_pos]
      have h1_sub : 0 ≤ 1 - 1 / (SecondTerm.T m + SecondTerm.V m) := by
        have : 1 / (SecondTerm.T m + SecondTerm.V m) ≤ 1 :=
          (div_le_one (by linarith only [hTV_ge])).2 (by linarith only [hTV_ge])
        linarith only [this]
      have hlead_id : SecondTerm.leading m - ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) =
          (n : ℝ) ^ 2 / (SecondTerm.T m + SecondTerm.V m) -
          ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (1 - 1 / (SecondTerm.T m + SecondTerm.V m)) := by
        unfold SecondTerm.leading; field_simp [(by linarith only [hTV_ge] : SecondTerm.T m + SecondTerm.V m ≠ 0)]; ring
      have hscale_le : (n : ℝ) ^ 2 / (SecondTerm.T m) ^ 2 ≤ SecondTerm.scale m := by
        unfold SecondTerm.scale
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hn_le_m_r 2) (by positivity)
      have hprod_nn : 0 ≤ ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * (1 - 1 / (SecondTerm.T m + SecondTerm.V m)) :=
        mul_nonneg hdiff_nn h1_sub
      have hC_scale : C * ((n : ℝ) ^ 2 / (SecondTerm.T m) ^ 2) ≤ C * SecondTerm.scale m :=
        mul_le_mul_of_nonneg_left hscale_le hC_pos.le
      linarith only [hE_eq, hr_gt, hlead_id, hprod_nn, hC_scale]
    have hdiv_le : ((CutRanks.totalCost n - r : ℕ) : ℝ) / K_n ^ 2 ≤
        t_n ^ 2 / (SecondTerm.T m + SecondTerm.V m) -
        C * (t_n / SecondTerm.T m) ^ 2 + (4 * (n : ℝ) + 1) * t_n ^ 2 / (n : ℝ) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hE_lt (by positivity : (0 : ℝ) ≤ K_n ^ 2)
      have h2 : ((n : ℝ) ^ 2 / (SecondTerm.T m + SecondTerm.V m) -
          C * ((n : ℝ) ^ 2 / (SecondTerm.T m) ^ 2) + (4 * (n : ℝ) + 1)) / K_n ^ 2 =
          t_n ^ 2 / (SecondTerm.T m + SecondTerm.V m) -
          C * (t_n / SecondTerm.T m) ^ 2 + (4 * (n : ℝ) + 1) * t_n ^ 2 / (n : ℝ) ^ 2 := by
        dsimp only [K_n]; field_simp [hn_pos.ne', htn_pos.ne', hTm_pos.ne', (by linarith only [hTV_ge] : SecondTerm.T m + SecondTerm.V m ≠ 0)]
      linarith only [h1, h2]
    have hterm1 : t_n ^ 2 / (SecondTerm.T m + SecondTerm.V m) ≤ t_n ^ 2 / (t_n + v_n) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [htn_pos, hvn_nn])
        (by linarith only [htn_le_Tm, hvn_le_Vm])
    have hterm2 : -1 ≤ t_n - v_n - t_n ^ 2 / (t_n + v_n) := by
      have hid : t_n - v_n - t_n ^ 2 / (t_n + v_n) = -v_n ^ 2 / (t_n + v_n) := by
        field_simp [(by linarith only [htn_pos, hvn_nn] : t_n + v_n ≠ 0)]; ring
      have hv2 : v_n ^ 2 ≤ t_n := logTwo_sq_le_self htn_ge
      have hle1 : v_n ^ 2 / (t_n + v_n) ≤ 1 :=
        (div_le_one (by linarith only [htn_pos, hvn_nn])).2 (by linarith only [hv2, hvn_nn])
      rw [neg_div] at hid; linarith only [hid, hle1]
    have hterm3 : (4 * (n : ℝ) + 1) * t_n ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := (one_le_pow₀ (by norm_num)).trans hn_10000
      nlinarith only [htn2_le_n5, hn_ge1, hn_pos, show (0 : ℝ) ≤ t_n ^ 2 by positivity]
    have hterm4 : C / 2 ≤ C * (t_n / SecondTerm.T m) ^ 2 := by
      nlinarith only [hratio_sq, hC_pos]
    dsimp only [C] at hterm4
    linarith only [hdiv_le, hterm1, hterm2, hterm3, hterm4]
  -- 3. Apply doubling_cut_exists (SECOND-TERM.md §1)
  obtain ⟨s_real, p_cut, k, l, hs_ge_S₀, hs_le_t8, hp_cut_eq, hk_eq, hkl, hpk, hp_ge,
      h8s_le, _, he_tail_le, hU_card⟩ :=
    doubling_cut_exists n r (P.loss ⊤) S₀_all hS₀_ge16 hn_256 hr_budget ha_lo
  have hp_cut_le_n : p_cut ≤ n := by omega
  have hs_global : S₀_global ≤ s_real := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hs_ge_S₀
  have hs_term : S₀_term ≤ s_real := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hs_ge_S₀
  have hs_sched : S₀_sched ≤ s_real := ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge_S₀
  -- 4. Build chronological BlockSchedule (SECOND-TERM.md §2)
  have hloss_tot : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) ≤ t_n * K_n ^ 2 := by
    have h1 : ∑ j ∈ range p_cut, P.loss ⊤ j ≤ CutRanks.totalCost n - r :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono hp_cut_le_n)).trans (by omega)
    have h2 : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) ≤ ((CutRanks.totalCost n - r : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast h1
    have h3 : ((CutRanks.totalCost n - r : ℕ) : ℝ) / K_n ^ 2 ≤ t_n := by
      linarith only [ha_lo, hvn_nn, hS₀_pos]
    exact h2.trans ((div_le_iff₀ (by positivity)).1 h3)
  obtain ⟨sched⟩ := block_schedule_exists P n p_cut s_real hn_sched hs_sched hs_le_t8
    hp_cut_le_n hp_ge hloss_tot
  -- 5. Run global_rolling_fourier_v4 (SECOND-TERM.md §§2–4)
  let s₀ : Reach P 0 := ⟨P.old 0, ProjectiveSections.state_start valid (Nat.zero_le n)⟩
  obtain ⟨s_end, A, _, _, S, x_out, hScard, hsrc, hsmall, hpair, hcap⟩ :=
    global_rolling_fourier_v4 valid hp_cut_le_n hn_global hs_global hs_le_t8
      hr_budget hp_cut_eq h8s_le sched s₀
  -- 6. Instantiate terminal numerical parameters & trigger TerminalRetained contradiction (§5)
  set e_tail : ℕ := CutRanks.totalCost n - r - ∑ j ∈ range p_cut, P.loss ⊤ j
  set U : Finset ℕ := (Ico p_cut k).filter (fun i => (P.loss ⊤ i : ℝ) ≤ 128 * K_n)
  obtain ⟨h_t, m_t, u_t, a_t, b_t, w_t,
      hsmall_p, hfew, hsize, heco, hready, henough, hroom, hreserve, hexcess⟩ :=
    hterm_params n r k l e_tail U.card s_real (sched.L sched.g)
      hn_term hs_term hs_le_t8 hr_le_tc hkl hk_eq he_tail_le hU_card sched.hL_g_lb
  have hplan : ∀ j ∈ U, p_cut ≤ j ∧ j < k ∧ P.loss ⊤ j ≤ ⌈128 * K_n⌉₊ := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    refine ⟨hj.1.1, hj.1.2, ?_⟩
    have h1 : (P.loss ⊤ j : ℝ) ≤ (⌈128 * K_n⌉₊ : ℝ) := hj.2.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hbudget : CutRanks.totalCost (k + l) ≤ r + (∑ j ∈ range p_cut, P.loss ⊤ j) + e_tail := by
    rw [hkl]; dsimp only [e_tail]; omega
  have hp_nn : (0 : ℝ) ≤ 1 / (K_n * (sched.L sched.g) ^ (9 / 10 : ℝ)) := by
    have hs_pos : 0 < s_real := lt_of_lt_of_le hS₀_pos hs_ge_S₀
    have hLg_pos : 0 < sched.L sched.g := lt_of_lt_of_le (by positivity) sched.hL_g_lb
    positivity
  exact rolling_terminal_obstruction (hkl ▸ game) hpk hpk hplan
    s_end S hScard x_out hsrc
    (1 / (K_n * (sched.L sched.g) ^ (9 / 10 : ℝ))) ((2 : ℝ) ^ (-2 * t_n - 3 * s_real)) b_t w_t
    hp_nn hsmall hpair hcap hsmall_p hfew hsize heco hready henough hroom hreserve hbudget hexcess

/-- Unconditional Chapter 5 reverse bound (`SecondTerm.ReverseBound`). -/
theorem chapter5_reverse_bound : SecondTerm.ReverseBound :=
  SecondTerm.reverse_of_obstructions chapter5_rational_obstructions

/-- Unconditional Chapter 5 full second-order asymptotic theorem:
`SecondTerm.TwoTerm ∧ SecondTerm.BoundedRemainder ∧ ∀ᶠ m in atTop, 0 < SecondTerm.deficit m`. -/
theorem chapter5_second_term_unconditional :
    SecondTerm.TwoTerm ∧ SecondTerm.BoundedRemainder ∧
      ∀ᶠ m : ℕ in Filter.atTop, 0 < SecondTerm.deficit m :=
  TaperedConstruction.of_obstructions chapter5_rational_obstructions

end
end MultiplicationBudget.RollingFourier
