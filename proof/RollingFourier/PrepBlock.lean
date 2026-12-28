module

public import RollingFourier.BlockStep

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section

/-- Helper: `replayPrefix` preserves `.val` across equal starting positions and equal states. -/
lemma replayPrefix_cast_val {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound a b len : ℕ} (valid : P.Valid bound n)
    (hab : a = b) (s : Reach P a) (t : Reach P b) (hval : s.val = t.val)
    (act : ℕ → Option (ℕ × ℕ)) (ha : a + len ≤ n) (hb : b + len ≤ n) :
    (replayPrefix valid s act len ha).val = (replayPrefix valid t act len hb).val := by
  subst hab
  have hst : s = t := Subtype.ext hval
  subst hst
  rfl

/-- Cleaner `0 < sched.L p` when `0 < s`. -/
lemma sched_L_pos {K : Type} [Field K] [CharZero K] {P : Route K} {n p_cut : ℕ} {s : ℝ}
    (sched : BlockSchedule P n p_cut s) (hs : 0 < s) (p : ℕ) (hp : p ∈ Icc 1 sched.g) :
    0 < sched.L p := by
  have hgen : ∀ k p, 1 ≤ p → p + k = sched.g → 0 < sched.L p := by
    intro k
    induction k with
    | zero =>
      intro p _ hk
      have : p = sched.g := by omega
      subst this; linarith [sched.hL_g_lb]
    | succ k ih =>
      intro p hp1 hk
      have hnext := ih (p + 1) (by omega) (by omega)
      have hst := sched.hscale p hp1 (by omega)
      linarith
  have ⟨hp1, hpg⟩ := mem_Icc.1 hp
  exact hgen (sched.g - p) p hp1 (by omega)

/-- Clean `sched.L p ≤ sched.L 1` using `sched_L_pos`. -/
lemma sched_L_le_L1' {K : Type} [Field K] [CharZero K] {P : Route K} {n p_cut : ℕ} {s : ℝ}
    (sched : BlockSchedule P n p_cut s) (hs : 0 < s) (p : ℕ) (hp : p ∈ Icc 1 sched.g) :
    sched.L p ≤ sched.L 1 := by
  have hgen : ∀ q, 1 ≤ q → q ≤ sched.g → sched.L q ≤ sched.L 1 := by
    intro q
    induction q with
    | zero => intro h; omega
    | succ m ih =>
      intro hm1 hmg
      by_cases hm0 : m = 0
      · subst hm0; exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hst := sched.hscale m (by omega) (by omega)
        have hpos := sched_L_pos sched hs (m + 1) (mem_Icc.2 ⟨by omega, hmg⟩)
        linarith
  have ⟨hp1, hpg⟩ := mem_Icc.1 hp
  exact hgen p hp1 hpg

/-- Helper: `2 ^ 100 ≤ sched.L p` for any `p ∈ Icc 1 sched.g`. -/
lemma sched_L_ge_pow100 {K : Type} [Field K] [CharZero K] {P : Route K} {n p_cut : ℕ} {s : ℝ}
    (sched : BlockSchedule P n p_cut s) (hs : 0 < s) (p : ℕ) (hp : p ∈ Icc 1 sched.g) :
    (2 : ℝ) ^ (100 : ℕ) ≤ sched.L p := by
  have hpos := sched_L_pos sched hs p hp
  have hlog := sched.hL_log p hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLeq : sched.L p = (2 : ℝ) ^ (logTwo (sched.L p)) := by
    unfold logTwo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hpos]
  rw [hLeq, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by norm_num) hlog)

/-- Helper: `1 ≤ K_real` from `N₀_sched ≤ n`. -/
lemma K_real_ge_one_of_N0 {n : ℕ} (hn : N₀_sched ≤ (n : ℝ)) :
    1 ≤ (n : ℝ) / logTwo (n : ℝ) := by
  have hn_10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hl1, _⟩ := log2_bounds
  have hn_ge256 : (256 : ℝ) ≤ (n : ℝ) :=
    (show (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 10000)).trans hn_10000)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge256]
  have ht_pos : 0 < logTwo (n : ℝ) := by
    unfold logTwo; exact div_pos (Real.log_pos (by linarith only [hn_ge256])) hlog2
  have h1 := logTwo_le_rpow (n : ℝ) (1 / 2) hn_pos (by norm_num)
  have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith only [hl1]
  have ht_le : logTwo (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine h1.trans ?_; rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
  have hn12 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hn_ge256 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    have h16 : (16 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 16 := by norm_num
    linarith only [this, h16]
  have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  exact (one_le_div ht_pos).2 (by nlinarith only [ht_le, hn12, hsq])

/-- Run the first `k` sum levels (`1 ≤ k ≤ sched.d p`) of preparation `p` inside Block `p + 1`,
starting at `sched.b_start (p + 1)` and ending at `sched.warm_end p (k - 1)`. -/
theorem run_sum_levels_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut p k M_start q_prev : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real)
    (hp : p ∈ Icc 1 sched.g) (hk1 : 1 ≤ k) (hk_le : k ≤ sched.d p)
    (G : ℕ → Finset ℕ) (ζ_prev : Law)
    (s_blk : Reach P (sched.b_start (p + 1)))
    (hG1_pos : 0 < (G 1).card) (hGp_pos : 0 < (G p).card)
    (hG1_lb : sched.L 1 * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G 1).card : ℝ))
    (hGp_lb : sched.L p * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G p).card : ℝ))
    (hG_card_sum : (G p).card + (G 1).card ≤ n)
    (hG1_sub : G 1 ⊆ s_blk.val) (hGp_sub : G p ⊆ s_blk.val)
    (hG1_pos_M : ∀ z ∈ G 1, 0 < z ∧ z ≤ M_start)
    (hGp_pos_M : ∀ z ∈ G p, 0 < z ∧ z ≤ M_start)
    (hM_start : sched.D ≤ (s_blk.val.filter fun a => M_start ≤ a).card)
    (hcard_ζ : Fintype.card ζ_prev.A ≤ n)
    (hq_prev : ((n : ℝ) / logTwo (n : ℝ)) ≤ (q_prev : ℝ) ∧ q_prev ≤ n)
    (hD_old : ∀ z : ℤ, OriginalOuter.atom ζ_prev.w ζ_prev.x z ≤
      (canonBMult (2 * q_prev) : ℝ) / (q_prev : ℝ)) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let len_k := sched.warm_end p (k - 1) - sched.b_start (p + 1)
    ∃ (act_sum : ℕ → Option (ℕ × ℕ)) (M_law : Law) (r_k : RetainedLevel M_law)
      (st : SumTrace (originalMixtures G p) k r_k.out)
      (posSets_p : ℕ → Finset ℕ) (R_p : ℕ → ℝ),
      let s_end := replayPrefix valid s_blk act_sum len_k (by
        have hrg := sched.hb_range (p + 1) (mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩)
        have hw := sched.hw_range p hp (k - 1) (by unfold prepLevels; split_ifs <;> omega)
        omega)
      s_blk.val ⊆ s_end.val ∧
      sched.D ≤ (s_end.val.filter fun a => 2 ^ k * M_start ≤ a).card ∧
      (r_k.S.card = poolSize K_real (sched.L p) k ∧
        Fintype.card r_k.out.A = poolSize K_real (sched.L p) k ∧
        r_k.T ≤ 2 * poolSize K_real (sched.L p) k ∧ r_k.eps ≤ 1e-4) ∧
      (∃ x_out : r_k.out.A → ℕ,
        (∀ a, r_k.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_end.val ∧ 0 < x_out a ∧ x_out a ≤ 2 ^ k * M_start)) ∧
      (∀ b, canonB0 K_real (sched.L p) ≤ b →
        b ≤ max (canonB0 K_real (sched.L p)) (max sched.D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_k.T), J.card = 16 * b ∧ (J.image r_k.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < sched.D →
        setMass r_k.out.w r_k.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) / (poolSize K_real (sched.L p) k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_k.out.w r_k.out.x z ≤
        (canonBMult (2 * poolSize K_real (sched.L p) k) : ℝ) / (poolSize K_real (sched.L p) k : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (prodWeight (prefixWeight : Fin r_k.T → ℝ) prefixWeight)
        (fun ab => r_k.sample ab.1 + r_k.sample ab.2) z ≤ canonCap K_real (sched.L p) k) ∧
      (∀ z : ℤ, OriginalOuter.atom (r_k.out.combine r_k.out).w (r_k.out.combine r_k.out).x z ≤
        2 * (1.01 : ℝ) ^ k / (sched.L p * K_real)) ∧
      (2 ≤ p → k = sched.d p → ∀ z : ℤ,
        OriginalOuter.atom (r_k.out.combine ζ_prev).w (r_k.out.combine ζ_prev).x z ≤
          2 * (1.01 : ℝ) ^ (sched.d p) / (sched.L p * K_real)) ∧
      (∀ j ∈ Icc 1 k, 0 ≤ R_p j) ∧
      ((∑ j ∈ Icc 1 k, R_p j) ≤
        ∑ u ∈ (range len_k).filter (fun u => act_sum u = none),
          routeOrdinaryLoss valid s_blk act_sum u) ∧
      (∀ j ∈ Icc 1 k,
        (posSets_p j).card = poolSize K_real (sched.L p) j ∧
        ∀ u ∈ posSets_p j, u ∈ availGates P K_real (sched.w_start p (j - 1)) (sched.w_end p (j - 1))) ∧
      (∀ u < len_k, (act_sum u).isSome = true ↔ sched.b_start (p + 1) + u ∈ (Icc 1 k).biUnion posSets_p) ∧
      ((∀ j ∈ Icc 1 k, ∀ u ∈ posSets_p j,
          2 * K_real - (P.loss ⊤ u : ℝ) ≤
            thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) ∨
        (∃ j0 < k,
          isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
            (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0 + 1)) (j0 + 1)))) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ z ∈ st.taggedRows h,
        z.2.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
        z.2.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
        z.2.eps ≤
          102400 * ((z.1 : ℝ) ^ 2 * K_real /
            (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p z.1) z.1 * sched.L p *
              canonWold K_real sched.L sched.d p z.1)) * (R_p z.1 / K_real ^ 2) +
          386 * (1 / sched.L p ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ))) := by
  classical
  intro K_real
  have hK_ge1 : 1 ≤ K_real := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_pos : 0 < sched.L p := sched_L_pos sched hs_pos p hp
  have hLp_log : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo (sched.L p) := sched.hL_log p hp
  have hLp_ub : sched.L p ≤ logTwo (n : ℝ) := sched.hL_ub p hp
  have hLp_100 : (2 : ℝ) ^ (100 : ℕ) ≤ sched.L p := sched_L_ge_pow100 sched hs_pos p hp
  have ⟨hdp_pos, _, _, hdp_log⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_pos hdp_log
  have hdp_log' : (sched.d p : ℝ) ≤ 3 * logTwo (sched.L p) := hdp_log
  have hblk_rg := sched.hb_range (p + 1) (mem_Icc.2 ⟨by omega, by have := (mem_Icc.1 hp).2; omega⟩)
  have hD_eq := sched.hD_eq
  -- Helper: poolSize K_real (sched.L p) j ≥ 2^28 * K_real and ≤ n for 1 ≤ j ≤ d p
  have hL_pool_j : ∀ j, 1 ≤ j → j ≤ sched.d p →
      (2 : ℝ) ^ 28 ≤ (sched.L p) ^ (1 / (32 * Real.sqrt (j : ℝ))) := by
    intro j hj1 hj_le
    have hj_ub : (j : ℝ) ≤ 3 * logTwo (sched.L p) + 1 := by
      have : (j : ℝ) ≤ (sched.d p : ℝ) := by exact_mod_cast hj_le
      linarith only [this, hdp_log']
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLeq : sched.L p = (2 : ℝ) ^ (logTwo (sched.L p)) := by
      unfold logTwo
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2.ne', Real.exp_log hLp_pos]
    rw [hLeq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hj4 : (j : ℝ) ≤ 4 * logTwo (sched.L p) := by linarith only [hj_ub, hLp_log]
    have hsqrt_le : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (logTwo (sched.L p)) := by
      have h := Real.sqrt_le_sqrt hj4
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact h
    have hsqrtL_ge : (2 : ℝ) ^ (11 : ℕ) ≤ Real.sqrt (logTwo (sched.L p)) := by
      have h := Real.sqrt_le_sqrt hLp_log
      rw [show (2 : ℝ) ^ (22 : ℕ) = ((2 : ℝ) ^ (11 : ℕ)) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)] at h
      exact h
    have hlogL_pos : 0 < logTwo (sched.L p) := lt_of_lt_of_le (by positivity) hLp_log
    have hsq : logTwo (sched.L p) = Real.sqrt (logTwo (sched.L p)) * Real.sqrt (logTwo (sched.L p)) :=
      (Real.mul_self_sqrt hlogL_pos.le).symm
    have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj1)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have hstep : ((28 : ℕ) : ℝ) * (32 * Real.sqrt (j : ℝ)) ≤ 28 * (32 * (2 * Real.sqrt (logTwo (sched.L p)))) := by
      push_cast; gcongr
    refine hstep.trans ?_
    conv_rhs => rw [hsq]
    have h1792 : (28 * (32 * 2) : ℝ) ≤ Real.sqrt (logTwo (sched.L p)) := le_trans (by norm_num) hsqrtL_ge
    nlinarith only [h1792, Real.sqrt_nonneg (logTwo (sched.L p))]
  -- Induction on k
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · -- Base case: k = 1 (j0 = 0, j = 1)
      subst hm0
      have hw0 := sched.hw_range p hp 0 (by unfold prepLevels; split_ifs <;> omega)
      -- Replay gap [b_start (p+1), w_start p 0) ordinarily
      set gap := sched.w_start p 0 - sched.b_start (p + 1)
      have hgap_le : sched.b_start (p + 1) + gap ≤ n := by omega
      have hgap_eq : sched.b_start (p + 1) + gap = sched.w_start p 0 := by omega
      let s_gap := replayOrd valid s_blk gap hgap_le
      let s_w : Reach P (sched.w_start p 0) := ⟨s_gap.val, hgap_eq ▸ s_gap.property⟩
      have hs_sub_w : s_blk.val ⊆ s_w.val := replayOrd_mono valid s_blk gap hgap_le
      have hM_w : sched.D ≤ (s_w.val.filter fun a => M_start ≤ a).card :=
        hM_start.trans (card_le_card (filter_subset_filter _ hs_sub_w))
      -- Source mixture properties at s_w
      have hLp_le_L1 := sched_L_le_L1' sched hs_pos p hp
      have hGp_ge : sched.L p * K_real / 2 ≤ ((G p).card : ℝ) := hGp_lb
      have hG1_ge : sched.L p * K_real / 2 ≤ ((G 1).card : ℝ) := by nlinarith only [hG1_lb, hLp_le_L1, hK_pos]
      obtain ⟨⟨x₀, hx₀_eq, hx₀_props⟩, hmix_mass⟩ :=
        originalMixtures_props G p s_w.val M_start hGp_pos hG1_pos
          (hGp_sub.trans hs_sub_w) (hG1_sub.trans hs_sub_w) hGp_pos_M hG1_pos_M
      have hcard_mix : Fintype.card (originalMixtures G p).A ≤ n := by
        rw [originalMixtures_card_le G p hGp_pos hG1_pos]; exact hG_card_sum
      have hWold1_eq : canonWold K_real sched.L sched.d p 1 = sched.L p * K_real / 2 := by
        unfold canonWold; simp
      have hWold1_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real sched.L sched.d p 1 := by
        rw [hWold1_eq]
        have h1 : (2 : ℝ) ^ 29 ≤ sched.L p := (show (2 : ℝ) ^ 29 ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num).trans hLp_100
        nlinarith only [h1, hK_pos]
      have hWold1_theta : K_real * (sched.L p) ^ (1 / (32 * Real.sqrt ((1 : ℕ) : ℝ))) ≤
          canonWold K_real sched.L sched.d p 1 ∨
          (K_real ≤ canonWold K_real sched.L sched.d p 1 ∧ sched.L p ≤ (2 : ℝ) ^ (1 : ℕ)) := by
        left; rw [hWold1_eq]
        simp only [Nat.cast_one, Real.sqrt_one, mul_one]
        have h1 : (sched.L p) ^ (1 / 32 : ℝ) ≤ sched.L p / 2 := by
          have hmul : sched.L p = (sched.L p) ^ (1 / 32 : ℝ) * (sched.L p) ^ (31 / 32 : ℝ) := by
            rw [← Real.rpow_add hLp_pos]; norm_num
          have h31 : (2 : ℝ) ≤ (sched.L p) ^ (31 / 32 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 31 / 32)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
            refine le_trans ?_ h
            conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          nlinarith only [hmul, h31, Real.rpow_pos_of_pos hLp_pos (1 / 32 : ℝ)]
        nlinarith only [h1, hK_pos]
      have hsmall₀ : ∀ U : Finset ℤ, U.card < ⌈128 * K_real⌉₊ + 1 →
          setMass (originalMixtures G p).w (originalMixtures G p).x U ≤
            16 * ((U.card : ℝ) + 0) / canonWold K_real sched.L sched.d p 1 := by
        intro U _
        rw [hWold1_eq]
        have hm := hmix_mass U
        have h1 : (U.card : ℝ) / ((G p).card : ℝ) ≤ (U.card : ℝ) / (sched.L p * K_real / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hGp_ge
        have h2 : (U.card : ℝ) / ((G 1).card : ℝ) ≤ (U.card : ℝ) / (sched.L p * K_real / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hG1_ge
        have h3 : ((U.card : ℝ) / ((G p).card : ℝ) + (U.card : ℝ) / ((G 1).card : ℝ)) / 2 ≤
            (U.card : ℝ) / (sched.L p * K_real / 2) := by linarith only [h1, h2]
        have h4 : (U.card : ℝ) / (sched.L p * K_real / 2) ≤ 16 * ((U.card : ℝ) + 0) / (sched.L p * K_real / 2) :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) U.card]) (by positivity)
        exact hm.trans (h3.trans h4)
      have hcap₀ : ∀ z : ℤ,
          OriginalOuter.atom ((originalMixtures G p).combine (originalMixtures G p)).w
            ((originalMixtures G p).combine (originalMixtures G p)).x z ≤
            2 * (1.01 : ℝ) ^ (1 - 1) / (sched.L p * K_real) := by
        intro z
        simp only [Nat.sub_self, pow_zero, mul_one]
        apply atom_combine_le_of_singleton
        intro y
        have hm := hmix_mass {y}
        simp only [card_singleton, Nat.cast_one] at hm
        have h1 : (1 : ℝ) / ((G p).card : ℝ) ≤ 1 / (sched.L p * K_real / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hGp_ge
        have h2 : (1 : ℝ) / ((G 1).card : ℝ) ≤ 1 / (sched.L p * K_real / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hG1_ge
        have h4 : 1 / (sched.L p * K_real / 2) = 2 / (sched.L p * K_real) := by ring
        exact hm.trans (by linarith)
      let δ_m : ℝ := if 2 ≤ p ∧ 1 = sched.d p then 1e-3 / (sched.L p * K_real) else 1
      have hδ_nn : 0 ≤ δ_m := by dsimp only [δ_m]; split_ifs <;> positivity
      have hδ_bd : δ_m = 1e-3 / (sched.L p * K_real) ∨ δ_m = 1 := by
        dsimp only [δ_m]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
      -- Call run_level_v4 on [w_start p 0, w_end p 0) + [w_end p 0, warm_end p 0)
      obtain ⟨act_lvl, r1, posSet1, R_ord1, hs_lvl, hM2, hr1_card, hR_ord1, hpos1, hdef1,
          hx1, hpack1, hsmall1, hatom1, hpair1, hself1, hmerge1, hrow1⟩ :=
        run_level_v4 (p_cut := p_cut) (j := 1) (M := M_start) (q_prev := q_prev)
          (L_p := sched.L p) (Wold := canonWold K_real sched.L sched.d p 1) (s₀_step := 0) (δ_merge := δ_m)
          valid (sched.w_start p 0) (sched.w_end p 0) (sched.warm_end p 0)
          ⟨hw0.2.1, hw0.2.2.1, hw0.2.2.2.trans hblk_rg.2.2, hp_cut⟩
          s_w (originalMixtures G p) (originalMixtures G p) ζ_prev x₀ x₀ hx₀_eq hx₀_eq
          hcard_mix hcard_mix hcard_ζ hn hLp_pos hLp_log hLp_ub le_rfl
          (by push_cast; linarith only [hLp_log])
          hWold1_ge hWold1_theta le_rfl (by positivity) hq_prev
          (by simpa [targetWinSize] using sched.hw_card p hp 0 (by unfold prepLevels; split_ifs <;> omega))
          (by simpa [hD_eq] using sched.hwarm_card p hp 0 (by unfold prepLevels; split_ifs <;> omega))
          (by simpa [hD_eq] using hM_w) hx₀_props hx₀_props hsmall₀ hsmall₀ hcap₀ hδ_nn hδ_bd hD_old
      -- Combine ordinary gap + act_lvl into act_sum on [b_start (p+1), warm_end p 0)
      let act_sum := appendAct gap (fun _ => none) act_lvl
      have hlen_eq : gap + (sched.warm_end p 0 - sched.w_start p 0) =
          sched.warm_end p 0 - sched.b_start (p + 1) := by omega
      have hs_eq : (replayPrefix valid s_blk act_sum (sched.warm_end p 0 - sched.b_start (p + 1)) (by omega)).val =
          (replayPrefix valid s_w act_lvl (sched.warm_end p 0 - sched.w_start p 0) (by omega)).val := by
        have h1 := replayPrefix_congr_len valid s_blk act_sum hlen_eq.symm (by omega) (by omega)
        have h2 := replayPrefix_ord_append valid s_blk act_lvl (len₁ := gap)
          (len₂ := sched.warm_end p 0 - sched.w_start p 0) (by omega)
        have h3 : (replayPrefix valid (replayPrefix valid s_blk (fun _ => none) gap hgap_le) act_lvl
            (sched.warm_end p 0 - sched.w_start p 0) (by omega)).val =
            (replayPrefix valid s_w act_lvl (sched.warm_end p 0 - sched.w_start p 0) (by omega)).val :=
          replayPrefix_cast_val valid hgap_eq s_gap s_w rfl act_lvl (by omega) (by omega)
        exact h1.trans (h2.trans h3)
      refine ⟨act_sum, _, r1, .next .zero r1, fun _ => posSet1, fun _ => R_ord1, ?_, ?_, hr1_card,
        ?_, fun b hb1 hb2 => hpack1 b hb1 (by rw [hD_eq] at hb2; omega), ?_, hatom1, hpair1, hself1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs_eq]; exact hs_sub_w.trans hs_lvl
      · rw [hs_eq, pow_one, hD_eq]; exact hM2
      · obtain ⟨x_out, hx1a, hx1b⟩ := hx1
        exact ⟨x_out, hx1a, fun a => by rw [hs_eq, pow_one]; exact hx1b a⟩
      · intro U hU; exact hsmall1 U (by omega)
      · intro hp2 hd1 z
        have hdm : δ_m = 1e-3 / (sched.L p * K_real) := by dsimp only [δ_m]; rw [ite_eq_left_iff]; intro h; exact absurd ⟨hp2, hd1⟩ h
        have h1 := hmerge1 z
        rw [hdm] at h1; rw [← hd1]
        have h2 : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (1 - 1) / (sched.L p * K_real) + 1e-3 / (sched.L p * K_real)) ≤
            2 * (1.01 : ℝ) ^ (1 : ℕ) / (sched.L p * K_real) := by
          have hpos : 0 < sched.L p * K_real := by positivity
          have hrew : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ (1 - 1) / (sched.L p * K_real) + 1e-3 / (sched.L p * K_real)) =
              ((1 + (1e-4 : ℝ)) * (2 + 1e-3)) / (sched.L p * K_real) := by norm_num; ring
          rw [hrew, pow_one]
          exact div_le_div_of_nonneg_right (by norm_num) hpos.le
        exact h1.trans h2
      · intro j hj; exact hR_ord1.1
      · simp only [Nat.sub_self, Icc_self, sum_singleton]
        refine hR_ord1.2.trans ?_
        have hsplit := routeOrdinaryLoss_append_split valid s_blk s_w (fun _ => none) act_lvl
          gap (sched.warm_end p 0 - sched.w_start p 0) hgap_eq.symm hgap_le (by omega) rfl
        have hnn : 0 ≤ ∑ k ∈ (range gap).filter (fun k => (none : Option (ℕ × ℕ)) = none),
            routeOrdinaryLoss valid s_blk (fun _ => none) k :=
          sum_nonneg fun k _ => routeOrdinaryLoss_nonneg valid s_blk (fun _ => none) k
        have hlen_sum : (∑ u ∈ (range (sched.warm_end p 0 - sched.b_start (p + 1))).filter (fun u => act_sum u = none),
            routeOrdinaryLoss valid s_blk act_sum u) =
            ∑ u ∈ (range (gap + (sched.warm_end p 0 - sched.w_start p 0))).filter (fun u => act_sum u = none),
              routeOrdinaryLoss valid s_blk act_sum u := by rw [hlen_eq]
        rw [hlen_sum, ← hsplit]
        linarith only [hnn]
      · intro j hj
        have hj1 : j = 1 := by rw [mem_Icc] at hj; omega
        subst hj1
        exact ⟨hpos1.1, hpos1.2.1⟩
      · intro u hu
        simp only [Nat.zero_add, Nat.sub_self] at hu
        simp only [Icc_self, singleton_biUnion]
        dsimp only [act_sum, appendAct]
        by_cases hlt : u < gap
        · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hmem
          have hW := hpos1.2.1 _ hmem
          unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
          omega
        · simp only [hlt, ↓reduceIte]
          have heq : sched.b_start (p + 1) + u = sched.w_start p 0 + (u - gap) := by omega
          rw [heq]
          exact hpos1.2.2 (u - gap) (by omega)
      · rcases hdef1 with hgood | hdef
        · left; intro j hj u hu
          have hj1 : j = 1 := by rw [mem_Icc] at hj; omega
          subst hj1; exact hgood u hu
        · right; exact ⟨0, by omega, hdef⟩
      · intro h hh z hz
        simp only [SumTrace.taggedRows, List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz
        exact hrow1 h hh
    · -- Inductive step: k = m + 1 with 1 ≤ m
      have hm1 : 1 ≤ m := by omega
      have hm_le : m ≤ sched.d p := by omega
      obtain ⟨act_prev, M_prev, r_m, st_m, posSets_prev, R_prev, hs_prev, hM_prev, hr_m_card,
          hx_m, hpack_m, hsmall_m, hatom_m, hpair_m, hself_m, _, hR_prev_nn, hR_prev_le,
          hpos_prev, hact_prev, hdef_prev, hrow_prev⟩ := ih hm1 hm_le
      have hwm := sched.hw_range p hp m (by unfold prepLevels; split_ifs <;> omega)
      have hwm_prev := sched.hw_range p hp (m - 1) (by unfold prepLevels; split_ifs <;> omega)
      have hmono_m := sched.hw_mono p hp (m - 1) (by unfold prepLevels; split_ifs <;> omega)
      have hwarm_le_w : sched.warm_end p (m - 1) ≤ sched.w_start p m := by
        simpa [show m - 1 + 1 = m by omega] using hmono_m
      set len_m := sched.warm_end p (m - 1) - sched.b_start (p + 1)
      set gap := sched.w_start p m - sched.warm_end p (m - 1)
      have hlen_m_le : sched.b_start (p + 1) + len_m ≤ n := by omega
      have hgap_le : sched.b_start (p + 1) + (len_m + gap) ≤ n := by omega
      have hpos_m_eq : sched.b_start (p + 1) + len_m = sched.warm_end p (m - 1) := by omega
      have hpos_w_eq : sched.b_start (p + 1) + len_m + gap = sched.w_start p m := by omega
      let s_m := replayPrefix valid s_blk act_prev len_m hlen_m_le
      let s_gap := replayOrd valid s_m gap (by omega)
      let s_w : Reach P (sched.w_start p m) := ⟨s_gap.val, hpos_w_eq ▸ s_gap.property⟩
      have hs_m_sub_w : s_m.val ⊆ s_w.val := replayOrd_mono valid s_m gap (by omega)
      have hM_w : sched.D ≤ (s_w.val.filter fun a => 2 ^ m * M_start ≤ a).card :=
        hM_prev.trans (card_le_card (filter_subset_filter _ hs_m_sub_w))
      obtain ⟨x_m, hxm_eq, hxm_props⟩ := hx_m
      have hxm_w : ∀ a, x_m a ∈ s_w.val ∧ 0 < x_m a ∧ x_m a ≤ 2 ^ m * M_start :=
        fun a => ⟨hs_m_sub_w (hxm_props a).1, (hxm_props a).2.1, (hxm_props a).2.2⟩
      have hWold_eq : canonWold K_real sched.L sched.d p (m + 1) = (poolSize K_real (sched.L p) m : ℝ) := by
        unfold canonWold
        have h1 : ¬ (m + 1 ≤ 1) := by omega
        have h2 : m + 1 ≤ sched.d p := hk_le
        simp [h1, h2]
      have hWold_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real sched.L sched.d p (m + 1) := by
        rw [hWold_eq]
        have h1 := poolSize_ge K_real (sched.L p) m
        have h2 := hL_pool_j m hm1 hm_le
        nlinarith only [h1, h2, hK_pos]
      have hWold_theta : K_real * (sched.L p) ^ (1 / (32 * Real.sqrt ((m + 1 : ℕ) : ℝ))) ≤
          canonWold K_real sched.L sched.d p (m + 1) ∨
          (K_real ≤ canonWold K_real sched.L sched.d p (m + 1) ∧ sched.L p ≤ (2 : ℝ) ^ (m + 1)) := by
        left; rw [hWold_eq]
        refine le_trans ?_ (poolSize_ge K_real (sched.L p) m)
        apply mul_le_mul_of_nonneg_left _ hK_pos.le
        apply Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hLp_100)
        apply one_div_le_one_div_of_le (by positivity)
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
        gcongr
      have hcard_rm : Fintype.card r_m.out.A ≤ n := by
        rw [hr_m_card.2.1]
        have h1 : (poolSize K_real (sched.L p) m : ℝ) ≤ (n : ℝ) := by
          have hq := poolSize_le_base K_real (sched.L p) m hK_ge1 (le_trans (by norm_num) hLp_100) hm1
          have hL32 : (sched.L p) ^ (1 / 32 : ℝ) ≤ logTwo (n : ℝ) / 2 := by
            have ha : (sched.L p) ^ (1 / 32 : ℝ) ≤ (sched.L p) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hLp_100) (by norm_num)
            have hb : 2 * (sched.L p) ^ (1 / 2 : ℝ) ≤ sched.L p := by
              have hmul : sched.L p = (sched.L p) ^ (1 / 2 : ℝ) * (sched.L p) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hLp_pos]; norm_num
              have hge2 : 2 ≤ (sched.L p) ^ (1 / 2 : ℝ) := by
                have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
                refine le_trans ?_ h
                conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              nlinarith only [hmul, hge2, Real.rpow_pos_of_pos hLp_pos (1 / 2 : ℝ)]
            linarith only [ha, hb, hLp_ub]
          have hKn : K_real * logTwo (n : ℝ) = (n : ℝ) := by
            dsimp only [K_real]; exact div_mul_cancel₀ _ (by
              have h1 := logTwo_S₀_sched
              have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
              have hn256 : (256 : ℝ) ≤ (n : ℝ) :=
                (show (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num).trans
                  ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 8 ≤ 10000)).trans
                    (N₀_sched_ge_pow10000.trans hn))
              unfold logTwo; exact (div_pos (Real.log_pos (by linarith only [hn256])) h2).ne')
          nlinarith only [hq, hL32, hKn, hK_pos]
        exact_mod_cast h1
      have hs0_le : (canonB0 K_real (sched.L p) : ℝ) ≤ 2 * (K_real / sched.L p ^ 2) := by
        have hKL2 : sched.L p ^ 2 ≤ K_real := by
          have hn10k : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn10k
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogn_pos : 0 < logTwo (n : ℝ) := by
            unfold logTwo
            exact div_pos (Real.log_pos (by
              have : (2 : ℝ) ≤ (2 : ℝ) ^ (10000 : ℕ) := by
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
                _ ≤ (2 : ℝ) ^ (10000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
              exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (this.trans hn10k))) hlog2_pos
          have ⟨hl1, _⟩ := log2_bounds
          have hlog_le : logTwo (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 6 : ℝ) := by
            have h1 := logTwo_le_rpow (n : ℝ) (1 / 6) hn_pos (by norm_num)
            have h2 : (1 / 12 : ℝ) ≤ (1 / 6 : ℝ) * Real.log 2 := by linarith only [hl1]
            refine h1.trans ?_; rw [div_le_iff₀ (by positivity)]
            nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ)]
          have hcube : (logTwo (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
            have h1 : (logTwo (n : ℝ)) ^ 3 ≤ (12 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogn_pos.le hlog_le 3
            have h2 : (12 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = 1728 * (n : ℝ) ^ (1 / 2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
              norm_num
            have h1728 : (1728 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
              have hge : ((1728 : ℝ) ^ (2 : ℕ)) ≤ (n : ℝ) :=
                (show (1728 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (24 : ℕ) by norm_num).trans
                  ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 24 ≤ 10000)).trans hn10k)
              have hr := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_natCast (1728 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1728)] at hr
              simpa using hr
            have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            nlinarith only [h1, h2, h1728, hsq, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
          have hLp2 : sched.L p ^ 2 ≤ (logTwo (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hLp_pos.le hLp_ub 2
          rw [show K_real = (n : ℝ) / logTwo (n : ℝ) from rfl, le_div_iff₀ hlogn_pos]
          nlinarith only [hLp2, hcube, hlogn_pos]
        have hge1 : 1 ≤ K_real / sched.L p ^ 2 := (one_le_div (by positivity)).2 hKL2
        have hle := canonB0_le K_real (sched.L p) hK_pos.le hLp_pos
        linarith only [hle, hge1]
      let δ_m : ℝ := if 2 ≤ p ∧ m + 1 = sched.d p then 1e-3 / (sched.L p * K_real) else 1
      have hδ_nn : 0 ≤ δ_m := by dsimp only [δ_m]; split_ifs <;> positivity
      have hδ_bd : δ_m = 1e-3 / (sched.L p * K_real) ∨ δ_m = 1 := by
        dsimp only [δ_m]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
      -- Call run_level_v4 for level m + 1 on [w_start p m, warm_end p m)
      obtain ⟨act_lvl, r_next, posSet_next, R_ord_next, hs_lvl, hM2, hr_next_card, hR_ord_next,
          hpos_next, hdef_next, hx_next, hpack_next, hsmall_next, hatom_next, hpair_next,
          hself_next, hmerge_next, hrow_next⟩ :=
        run_level_v4 (p_cut := p_cut) (j := m + 1) (M := 2 ^ m * M_start) (q_prev := q_prev)
          (L_p := sched.L p) (Wold := canonWold K_real sched.L sched.d p (m + 1))
          (s₀_step := (canonB0 K_real (sched.L p) : ℝ)) (δ_merge := δ_m)
          valid (sched.w_start p m) (sched.w_end p m) (sched.warm_end p m)
          ⟨hwm.2.1, hwm.2.2.1, hwm.2.2.2.trans hblk_rg.2.2, hp_cut⟩
          s_w r_m.out r_m.out ζ_prev x_m x_m hxm_eq hxm_eq
          hcard_rm hcard_rm hcard_ζ hn hLp_pos hLp_log hLp_ub (by omega)
          (by have : ((m + 1 : ℕ) : ℝ) ≤ (sched.d p : ℝ) := by exact_mod_cast hk_le
              linarith only [this, hdp_log'])
          hWold_ge hWold_theta (Nat.cast_nonneg _) hs0_le hq_prev
          (by simpa [targetWinSize] using sched.hw_card p hp m (by unfold prepLevels; split_ifs <;> omega))
          (by simpa [hD_eq] using sched.hwarm_card p hp m (by unfold prepLevels; split_ifs <;> omega))
          (by simpa [hD_eq] using hM_w) hxm_w hxm_w
          (fun U hU => by rw [hWold_eq]; exact hsmall_m U (by omega))
          (fun U hU => by rw [hWold_eq]; exact hsmall_m U (by omega))
          (by simpa [Nat.add_sub_cancel] using hself_m)
          hδ_nn hδ_bd hD_old
      -- Glue act_prev ++ none (gap) ++ act_lvl
      let act_tail := appendAct gap (fun _ => none) act_lvl
      let act_sum := appendAct len_m act_prev act_tail
      have hlen_tail : gap + (sched.warm_end p m - sched.w_start p m) =
          sched.warm_end p m - sched.warm_end p (m - 1) := by omega
      have hlen_tot : len_m + (gap + (sched.warm_end p m - sched.w_start p m)) =
          sched.warm_end p m - sched.b_start (p + 1) := by omega
      have hs_eq : (replayPrefix valid s_blk act_sum (sched.warm_end p m - sched.b_start (p + 1)) (by omega)).val =
          (replayPrefix valid s_w act_lvl (sched.warm_end p m - sched.w_start p m) (by omega)).val := by
        have h1 := replayPrefix_congr_len valid s_blk act_sum hlen_tot.symm (by omega) (by omega)
        have h2 := (replayPrefix_append_val valid s_blk act_prev act_tail len_m
          (gap + (sched.warm_end p m - sched.w_start p m)) hlen_m_le (by omega) (by omega)).symm
        have h3 := replayPrefix_ord_append valid s_m act_lvl (len₁ := gap)
          (len₂ := sched.warm_end p m - sched.w_start p m) (by omega)
        have h4 : (replayPrefix valid s_gap act_lvl (sched.warm_end p m - sched.w_start p m) (by omega)).val =
            (replayPrefix valid s_w act_lvl (sched.warm_end p m - sched.w_start p m) (by omega)).val :=
          replayPrefix_cast_val valid hpos_w_eq s_gap s_w rfl act_lvl (by omega) (by omega)
        exact h1.trans (h2.trans (h3.trans h4))
      let posSets_new : ℕ → Finset ℕ := fun j => if j = m + 1 then posSet_next else posSets_prev j
      let R_new : ℕ → ℝ := fun j => if j = m + 1 then R_ord_next else R_prev j
      refine ⟨act_sum, _, r_next, .next st_m r_next, posSets_new, R_new, ?_, ?_, hr_next_card,
        ?_, fun b hb1 hb2 => hpack_next b hb1 (by rw [hD_eq] at hb2; omega), ?_, hatom_next, hpair_next, hself_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [replayPrefix_congr_len valid s_blk act_sum (show sched.warm_end p (m + 1 - 1) - sched.b_start (p + 1) =
            sched.warm_end p m - sched.b_start (p + 1) by simp) (by simp only [Nat.add_sub_cancel]; omega) (by omega), hs_eq]
        exact hs_prev.trans (hs_m_sub_w.trans hs_lvl)
      · rw [replayPrefix_congr_len valid s_blk act_sum (show sched.warm_end p (m + 1 - 1) - sched.b_start (p + 1) =
            sched.warm_end p m - sched.b_start (p + 1) by simp) (by simp only [Nat.add_sub_cancel]; omega) (by omega), hs_eq, pow_succ', mul_assoc, hD_eq]
        exact hM2
      · obtain ⟨x_out, hxa, hxb⟩ := hx_next
        refine ⟨x_out, hxa, fun a => ?_⟩
        rw [replayPrefix_congr_len valid s_blk act_sum (show sched.warm_end p (m + 1 - 1) - sched.b_start (p + 1) =
            sched.warm_end p m - sched.b_start (p + 1) by simp) (by simp only [Nat.add_sub_cancel]; omega) (by omega), hs_eq, pow_succ', mul_assoc]
        exact hxb a
      · intro U hU; exact hsmall_next U (by omega)
      · intro hp2 hdm_eq z
        have hdm : δ_m = 1e-3 / (sched.L p * K_real) := by dsimp only [δ_m]; rw [ite_eq_left_iff]; intro h; exact absurd ⟨hp2, hdm_eq⟩ h
        have h1 := hmerge_next z
        rw [hdm, Nat.add_sub_cancel] at h1
        have h2 : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ m / (sched.L p * K_real) + 1e-3 / (sched.L p * K_real)) ≤
            2 * (1.01 : ℝ) ^ (m + 1) / (sched.L p * K_real) := by
          have hpos : 0 < sched.L p * K_real := by positivity
          have h101 : (1 : ℝ) ≤ (1.01 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hnum : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ m + 1e-3) ≤ 2 * (1.01 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; nlinarith only [h101]
          have hrew : (1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ m / (sched.L p * K_real) + 1e-3 / (sched.L p * K_real)) =
              ((1 + (1e-4 : ℝ)) * (2 * (1.01 : ℝ) ^ m + 1e-3)) / (sched.L p * K_real) := by ring
          rw [hrew]
          exact div_le_div_of_nonneg_right hnum hpos.le
        simpa [hdm_eq] using h1.trans h2
      · intro j hj
        dsimp only [R_new]
        split_ifs with hjm
        · exact hR_ord_next.1
        · exact hR_prev_nn j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
      · rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]
        have hsum_prev : ∑ j ∈ Icc 1 m, R_new j = ∑ j ∈ Icc 1 m, R_prev j := by
          apply sum_congr rfl; intro j hj
          have hne : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
          simp [R_new, hne]
        rw [hsum_prev]
        simp only [R_new, ↓reduceIte]
        simp only [Nat.add_sub_cancel]
        have hlen_sum : (∑ u ∈ (range (sched.warm_end p m - sched.b_start (p + 1))).filter (fun u => act_sum u = none),
            routeOrdinaryLoss valid s_blk act_sum u) =
            ∑ u ∈ (range (len_m + (gap + (sched.warm_end p m - sched.w_start p m)))).filter (fun u => act_sum u = none),
              routeOrdinaryLoss valid s_blk act_sum u := by rw [hlen_tot]
        have hsplit1 := routeOrdinaryLoss_append_split valid s_blk s_m act_prev act_tail
          len_m (gap + (sched.warm_end p m - sched.w_start p m)) rfl hlen_m_le (by omega) rfl
        have hsplit2 := routeOrdinaryLoss_append_split valid s_m s_w (fun _ => none) act_lvl
          gap (sched.warm_end p m - sched.w_start p m) hpos_w_eq.symm (by omega) (by omega) rfl
        have hnn_gap : 0 ≤ ∑ k ∈ (range gap).filter (fun k => (none : Option (ℕ × ℕ)) = none),
            routeOrdinaryLoss valid s_m (fun _ => none) k :=
          sum_nonneg fun k _ => routeOrdinaryLoss_nonneg valid s_m (fun _ => none) k
        rw [hlen_sum, ← hsplit1, ← hsplit2]
        linarith only [hR_prev_le, hR_ord_next.2, hnn_gap]
      · intro j hj
        dsimp only [posSets_new]
        split_ifs with hjm
        · subst hjm; exact ⟨hpos_next.1, hpos_next.2.1⟩
        · exact hpos_prev j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
      · intro u hu
        simp only [Nat.add_sub_cancel] at hu
        have hbi : (Icc 1 (m + 1)).biUnion posSets_new = posSet_next ∪ (Icc 1 m).biUnion posSets_prev := by
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
              biUnion_insert]
          congr 1
          · simp [posSets_new]
          · apply biUnion_congr rfl; intro j hj
            have hne : j ≠ m + 1 := by have := (mem_Icc.1 hj).2; omega
            simp [posSets_new, hne]
        rw [hbi, mem_union]
        dsimp only [act_sum, appendAct]
        by_cases h1 : u < len_m
        · simp only [h1, ↓reduceIte]
          rw [hact_prev u h1]
          constructor
          · exact Or.inr
          · rintro (hnext | hprev)
            · exfalso
              have hW := hpos_next.2.1 _ hnext
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              omega
            · exact hprev
        · simp only [h1, ↓reduceIte]
          dsimp only [act_tail, appendAct]
          by_cases h2 : u - len_m < gap
          · simp only [h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
            refine ⟨?_, ?_⟩
            · intro hnext
              have hW := hpos_next.2.1 _ hnext
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              omega
            · intro hprev
              obtain ⟨j, hj, hmem⟩ := mem_biUnion.1 hprev
              have hW := (hpos_prev j hj).2 _ hmem
              unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
              have hj_le_m : j - 1 ≤ m - 1 := by have := (mem_Icc.1 hj).2; omega
              have hwarm_le : sched.w_end p (j - 1) ≤ sched.warm_end p (m - 1) := by
                have hgen : ∀ a b, a ≤ b → b < prepLevels sched.d p → sched.w_end p a ≤ sched.warm_end p b := by
                  intro a b hab hb
                  induction b with
                  | zero =>
                    have : a = 0 := by omega
                    subst this; exact (sched.hw_range p hp 0 hb).2.2.1.le
                  | succ b ihb =>
                    by_cases hEq : a = b + 1
                    · subst hEq; exact (sched.hw_range p hp (b + 1) hb).2.2.1.le
                    · have h1 := ihb (by omega) (by omega)
                      have h2 := sched.hw_mono p hp b hb
                      have h3 := sched.hw_range p hp (b + 1) hb
                      omega
                exact hgen (j - 1) (m - 1) hj_le_m (by unfold prepLevels; split_ifs <;> omega)
              omega
          · simp only [h2, ↓reduceIte]
            have heq : sched.b_start (p + 1) + u = sched.w_start p m + (u - len_m - gap) := by omega
            rw [heq, hpos_next.2.2 (u - len_m - gap) (by omega)]
            constructor
            · exact Or.inl
            · rintro (hnext | hprev)
              · exact hnext
              · exfalso
                obtain ⟨j, hj, hmem⟩ := mem_biUnion.1 hprev
                have hW := (hpos_prev j hj).2 _ hmem
                unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
                have hj_le_m : j - 1 ≤ m - 1 := by have := (mem_Icc.1 hj).2; omega
                have hwarm_le : sched.w_end p (j - 1) ≤ sched.warm_end p (m - 1) := by
                  have hgen : ∀ a b, a ≤ b → b < prepLevels sched.d p → sched.w_end p a ≤ sched.warm_end p b := by
                    intro a b hab hb
                    induction b with
                    | zero =>
                      have : a = 0 := by omega
                      subst this; exact (sched.hw_range p hp 0 hb).2.2.1.le
                    | succ b ihb =>
                      by_cases hEq : a = b + 1
                      · subst hEq; exact (sched.hw_range p hp (b + 1) hb).2.2.1.le
                      · have h1 := ihb (by omega) (by omega)
                        have h2 := sched.hw_mono p hp b hb
                        have h3 := sched.hw_range p hp (b + 1) hb
                        omega
                  exact hgen (j - 1) (m - 1) hj_le_m (by unfold prepLevels; split_ifs <;> omega)
                omega
      · rcases hdef_prev with hgood_prev | ⟨j0, hj0, hdef0⟩
        · rcases hdef_next with hgood_next | hdef_m
          · left
            intro j hj u hu
            dsimp only [posSets_new] at hu
            split_ifs at hu with hjm
            · subst hjm; exact hgood_next u hu
            · exact hgood_prev j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩) u hu
          · right; exact ⟨m, by omega, hdef_m⟩
        · right; exact ⟨j0, by omega, hdef0⟩
      · intro h hh z hz
        simp only [SumTrace.taggedRows, List.mem_cons] at hz
        rcases hz with rfl | hmem
        · simp only [R_new, ↓reduceIte]
          exact hrow_next h hh
        · have hprev_row := hrow_prev (2 * h) (by omega) z hmem
          have hz_le : z.1 ≤ m := by
            have := (st_m.tagged_exponent (2 * h) z.1 z.2 hmem).2.1
            omega
          have hne : z.1 ≠ m + 1 := by omega
          simpa [R_new, hne] using hprev_row

end
end MultiplicationBudget.RollingFourier
