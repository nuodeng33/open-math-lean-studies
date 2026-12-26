module

public import RollingFourier.PrepBlock

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section

/-- Helper: `L p ^ (1 / (32 * √j)) ≥ 2 ^ 28` whenever `2^22 ≤ logTwo (L p)` and `1 ≤ j ≤ 3 * logTwo (L p) + 1`. -/
lemma rpow_pool_ge_pow28 (L_p : ℝ) (j : ℕ)
    (hLp_pos : 0 < L_p) (hLp_log : (2 : ℝ) ^ (22 : ℕ) ≤ logTwo L_p)
    (hj1 : 1 ≤ j) (hj_ub : (j : ℝ) ≤ 3 * logTwo L_p + 1) :
    (2 : ℝ) ^ 28 ≤ L_p ^ (1 / (32 * Real.sqrt (j : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLeq : L_p = (2 : ℝ) ^ (logTwo L_p) := by
    unfold logTwo
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hLp_pos]
  rw [hLeq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hj4 : (j : ℝ) ≤ 4 * logTwo L_p := by linarith only [hj_ub, hLp_log]
  have hsqrt_le : Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (logTwo L_p) := by
    have h := Real.sqrt_le_sqrt hj4
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    exact h
  have hsqrtL_ge : (2 : ℝ) ^ (11 : ℕ) ≤ Real.sqrt (logTwo L_p) := by
    have h := Real.sqrt_le_sqrt hLp_log
    rw [show (2 : ℝ) ^ (22 : ℕ) = ((2 : ℝ) ^ (11 : ℕ)) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)] at h
    exact h
  have hlogL_pos : 0 < logTwo L_p := lt_of_lt_of_le (by positivity) hLp_log
  have hsq : logTwo L_p = Real.sqrt (logTwo L_p) * Real.sqrt (logTwo L_p) :=
    (Real.mul_self_sqrt hlogL_pos.le).symm
  have hsqrt_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj1)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have hstep : ((28 : ℕ) : ℝ) * (32 * Real.sqrt (j : ℝ)) ≤ 28 * (32 * (2 * Real.sqrt (logTwo L_p))) := by
    push_cast; gcongr
  refine hstep.trans ?_
  conv_rhs => rw [hsq]
  have h1792 : (28 * (32 * 2) : ℝ) ≤ Real.sqrt (logTwo L_p) := le_trans (by norm_num) hsqrtL_ge
  nlinarith only [h1792, Real.sqrt_nonneg (logTwo L_p)]

/-- Helper: `sched.L p ^ 2 ≤ K_real` under `N₀_sched ≤ n`. -/
lemma sched_L_sq_le_K_real {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) :
    sched.L p ^ 2 ≤ (n : ℝ) / logTwo (n : ℝ) := by
  have hn10k : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn10k
  have hLp_pos := sched_L_pos sched hs_pos p hp
  have hLp_ub := sched.hL_ub p hp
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
  have hLp2 : sched.L p ^ 2 ≤ (logTwo (n : ℝ)) ^ 2 := pow_le_pow_left₀ hLp_pos.le hLp_ub 2
  rw [le_div_iff₀ hlogn_pos]
  nlinarith only [hLp2, hcube, hlogn_pos]

/-- Helper: `poolSize K_real (sched.L p) j ≤ n` for `1 ≤ j` under `N₀_sched ≤ n`. -/
lemma poolSize_le_n_of_sched {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p j : ℕ} {s_real : ℝ}
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g) (hj1 : 1 ≤ j) :
    poolSize ((n : ℝ) / logTwo (n : ℝ)) (sched.L p) j ≤ n := by
  set K_real := (n : ℝ) / logTwo (n : ℝ)
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_pos := sched_L_pos sched hs_pos p hp
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have hLp_ub := sched.hL_ub p hp
  have h1 : (poolSize K_real (sched.L p) j : ℝ) ≤ (n : ℝ) := by
    have hq := poolSize_le_base K_real (sched.L p) j hK_ge1 (le_trans (by norm_num) hLp_100) hj1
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
      dsimp only [K_real]
      apply div_mul_cancel₀
      have hn10k : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      unfold logTwo
      exact (div_pos (Real.log_pos (by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (10000 : ℕ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (10000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (this.trans hn10k))) hlog2).ne'
    nlinarith only [hq, hL32, hKn, hK_pos]
  exact_mod_cast h1

/-- Helper: `sched.w_end p a ≤ sched.warm_end p b` for `a ≤ b < prepLevels sched.d p`. -/
lemma sched_w_end_le_warm_end {K : Type} [Field K] [CharZero K]
    {P : Route K} {n p_cut p a b : ℕ} {s_real : ℝ}
    (sched : BlockSchedule P n p_cut s_real) (hp : p ∈ Icc 1 sched.g)
    (hab : a ≤ b) (hb : b < prepLevels sched.d p) :
    sched.w_end p a ≤ sched.warm_end p b := by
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

/-- Helper: uniform law on `Fin q` (for `0 < q`), used as dummy `ζ_prev` at `p = 1`. -/
def uniformFinLaw (q : ℕ) (hq : 0 < q) : Law where
  A := Fin q
  inst := inferInstance
  w := fun _ => (1 : ℝ) / (q : ℝ)
  x := fun a => (a.1 : ℤ)
  nonneg := fun _ => by positivity
  total := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq_pos.ne']

lemma uniformFinLaw_atom_le (q : ℕ) (hq : 0 < q) (z : ℤ) :
    OriginalOuter.atom (uniformFinLaw q hq).w (uniformFinLaw q hq).x z ≤ 1 / (q : ℝ) := by
  unfold OriginalOuter.atom uniformFinLaw
  dsimp only
  have hle : (∑ a : Fin q, if (a.1 : ℤ) = z then (1 : ℝ) / (q : ℝ) else 0) ≤
      ∑ a : Fin q, if (a.1 : ℤ) = z then (1 : ℝ) / (q : ℝ) else 0 := le_rfl
  by_cases hz : ∃ a₀ : Fin q, (a₀.1 : ℤ) = z
  · obtain ⟨a₀, ha₀⟩ := hz
    have hsum : (∑ a : Fin q, if (a.1 : ℤ) = z then (1 : ℝ) / (q : ℝ) else 0) = (1 : ℝ) / (q : ℝ) := by
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro a _ hne
        have hne' : (a.1 : ℤ) ≠ z := by
          intro heq
          apply hne
          exact Fin.ext (by omega)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [hsum]
  · push Not at hz
    have hsum : (∑ a : Fin q, if (a.1 : ℤ) = z then (1 : ℝ) / (q : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a _; simp [hz a]
    rw [hsum]; positivity

/-- Helper: `1 ≤ canonBMult m` for `1 ≤ m`. -/
lemma one_le_canonBMult (m : ℕ) : 1 ≤ canonBMult m := by
  unfold canonBMult
  exact le_trans (by norm_num) (le_max_left _ _)

/-- Helper: `canonB0 K_real L₂ ≤ canonB0 K_real L₁` when `0 < L₁ ≤ L₂` and `0 ≤ K_real`. -/
lemma canonB0_anti (K_real L₁ L₂ : ℝ) (hK : 0 ≤ K_real) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) :
    canonB0 K_real L₂ ≤ canonB0 K_real L₁ := by
  unfold canonB0
  exact max_le_max_left 1 (Nat.ceil_mono
    (div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hL₁.le hL 2)))

/-- Run full Preparation 1 inside Block 2 (`[b_start 2, b_end 2)`): `d 1` sum levels followed by
the ordinary tail `[warm_end 1 (d 1 - 1), b_end 2)`. -/
theorem run_prep_block_first_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut M_start : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real)
    (G : ℕ → Finset ℕ) (s_blk : Reach P (sched.b_start 2))
    (hG1_pos : 0 < (G 1).card)
    (hG1_lb : sched.L 1 * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G 1).card : ℝ))
    (hG1_card2 : (G 1).card + (G 1).card ≤ n)
    (hG1_sub : G 1 ⊆ s_blk.val)
    (hG1_pos_M : ∀ z ∈ G 1, 0 < z ∧ z ≤ M_start)
    (hM_start : sched.D ≤ (s_blk.val.filter fun a => M_start ≤ a).card) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let len_blk := sched.b_end 2 - sched.b_start 2
    ∃ (act_blk : ℕ → Option (ℕ × ℕ)) (M_law : Law) (r_out : RetainedLevel M_law)
      (pt : PreparationTrace (originalMixtures G) sched.d 1 r_out.out)
      (posSets_1 : ℕ → Finset ℕ) (R_1 : ℕ → ℝ),
      let s_end := replayPrefix valid s_blk act_blk len_blk (by
        have hrg := sched.hb_range 2 (mem_Icc.2 ⟨by omega, by have := sched.hg_ge; omega⟩)
        omega)
      s_blk.val ⊆ s_end.val ∧
      sched.D ≤ (s_end.val.filter fun a => 2 ^ (sched.d 1) * M_start ≤ a).card ∧
      (r_out.S.card = poolSize K_real (sched.L 1) (sched.d 1) ∧
        Fintype.card r_out.out.A = poolSize K_real (sched.L 1) (sched.d 1) ∧
        r_out.T ≤ 2 * poolSize K_real (sched.L 1) (sched.d 1) ∧ r_out.eps ≤ 1e-4) ∧
      (∃ x_out : r_out.out.A → ℕ,
        (∀ a, r_out.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_end.val ∧ 0 < x_out a ∧ x_out a ≤ 2 ^ (sched.d 1) * M_start)) ∧
      (∀ b, canonB0 K_real (sched.L 1) ≤ b →
        b ≤ max (canonB0 K_real (sched.L 1)) (max sched.D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_out.T), J.card = 16 * b ∧ (J.image r_out.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < sched.D →
        setMass r_out.out.w r_out.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (sched.L 1) : ℝ)) / (poolSize K_real (sched.L 1) (sched.d 1) : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_out.out.w r_out.out.x z ≤
        (canonBMult (2 * poolSize K_real (sched.L 1) (sched.d 1)) : ℝ) /
          (poolSize K_real (sched.L 1) (sched.d 1) : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (r_out.out.combine r_out.out).w (r_out.out.combine r_out.out).x z ≤
        2 * (1.01 : ℝ) ^ (sched.d 1) / (sched.L 1 * K_real)) ∧
      (∀ j ∈ Icc 1 (sched.d 1), 0 ≤ R_1 j) ∧
      ((∑ j ∈ Icc 1 (sched.d 1), R_1 j) ≤
        ∑ u ∈ (range len_blk).filter (fun u => act_blk u = none),
          routeOrdinaryLoss valid s_blk act_blk u) ∧
      (∀ j ∈ Icc 1 (sched.d 1),
        (posSets_1 j).card = poolSize K_real (sched.L 1) j ∧
        ∀ u ∈ posSets_1 j, u ∈ availGates P K_real (sched.w_start 1 (j - 1)) (sched.w_end 1 (j - 1))) ∧
      (∀ u < len_blk, (act_blk u).isSome = true ↔ sched.b_start 2 + u ∈ (Icc 1 (sched.d 1)).biUnion posSets_1) ∧
      ((∀ j ∈ Icc 1 (sched.d 1), ∀ u ∈ posSets_1 j,
          2 * K_real - (P.loss ⊤ u : ℝ) ≤
            thetaLevel K_real (sched.L 1) (canonWold K_real sched.L sched.d 1 j) j * K_real) ∨
        (∃ j0 < prepLevels sched.d 1,
          isDeficient P (availGates P K_real (sched.w_start 1 j0) (sched.w_end 1 j0)) K_real
            (thetaLevel K_real (sched.L 1) (canonWold K_real sched.L sched.d 1 (j0 + 1)) (j0 + 1)))) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ pt.taggedRows h,
        tr.prep = 1 ∧ 1 ≤ tr.level ∧ tr.level ≤ sched.d 1 ∧
        tr.data.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
        tr.data.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
        tr.data.eps ≤
          102400 * ((tr.level : ℝ) ^ 2 * K_real /
            (thetaLevel K_real (sched.L 1) (canonWold K_real sched.L sched.d 1 tr.level) tr.level * sched.L 1 *
              canonWold K_real sched.L sched.d 1 tr.level)) * (R_1 tr.level / K_real ^ 2) +
          386 * (1 / sched.L 1 ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ))) := by
  classical
  intro K_real len_blk
  have hp1 : (1 : ℕ) ∈ Icc 1 sched.g := mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩
  have hL1_100 := sched_L_ge_pow100 sched hs_pos 1 hp1
  have ⟨hd1_pos, _, _, _⟩ := canonD_specs (sched.L 1) hL1_100
  rw [← sched.hd_eq 1 hp1] at hd1_pos
  have hblk2_rg := sched.hb_range 2 (mem_Icc.2 ⟨by omega, by have := sched.hg_ge; omega⟩)
  have hw_last : sched.b_start 2 ≤ sched.w_start 1 (sched.d 1 - 1) ∧
      sched.w_start 1 (sched.d 1 - 1) < sched.w_end 1 (sched.d 1 - 1) ∧
      sched.w_end 1 (sched.d 1 - 1) < sched.warm_end 1 (sched.d 1 - 1) ∧
      sched.warm_end 1 (sched.d 1 - 1) ≤ sched.b_end 2 :=
    sched.hw_range 1 hp1 (sched.d 1 - 1) (by unfold prepLevels; simp; omega)
  have hK_ge1 := K_real_ge_one_of_N0 hn
  set q_dummy := poolSize K_real (sched.L 1) (sched.d 1)
  have hq_geK : K_real ≤ (q_dummy : ℝ) := by
    have h1 := poolSize_ge K_real (sched.L 1) (sched.d 1)
    have h2 : (1 : ℝ) ≤ (sched.L 1) ^ (1 / (32 * Real.sqrt ((sched.d 1 : ℕ) : ℝ))) :=
      Real.one_le_rpow (le_trans (by norm_num) hL1_100) (by positivity)
    nlinarith only [h1, h2, hK_ge1]
  have hq_pos : 0 < q_dummy := by
    have : (0 : ℝ) < (q_dummy : ℝ) := by linarith only [hq_geK, hK_ge1]
    exact_mod_cast this
  have hq_le_n : q_dummy ≤ n := poolSize_le_n_of_sched hn hs_pos sched hp1 hd1_pos
  let ζ_dummy := uniformFinLaw q_dummy hq_pos
  have hD_dummy : ∀ z : ℤ, OriginalOuter.atom ζ_dummy.w ζ_dummy.x z ≤
      (canonBMult (2 * q_dummy) : ℝ) / (q_dummy : ℝ) := by
    intro z
    refine (uniformFinLaw_atom_le q_dummy hq_pos z).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast one_le_canonBMult (2 * q_dummy)
  -- Run the d 1 sum levels
  obtain ⟨act_sum, M_law, r_out, st, posSets_1, R_1, hs_sum, hM_sum, hr_card, hx_sum, hpack,
      hsmall, hatom, _, hself, _, hR_nn, hR_le, hpos_spec, hact_sum, hdef_sum, hrow_sum⟩ :=
    run_sum_levels_v4 (q_prev := q_dummy) valid hp_cut hn hs_pos sched hp1 hd1_pos le_rfl
      G ζ_dummy s_blk hG1_pos hG1_pos hG1_lb hG1_lb hG1_card2 hG1_sub hG1_sub hG1_pos_M hG1_pos_M
      hM_start (by simp [ζ_dummy, uniformFinLaw]; exact hq_le_n) ⟨hq_geK, hq_le_n⟩ hD_dummy
  -- Append ordinary tail [warm_end 1 (d 1 - 1), b_end 2)
  set len_sum := sched.warm_end 1 (sched.d 1 - 1) - sched.b_start 2
  set tail := sched.b_end 2 - sched.warm_end 1 (sched.d 1 - 1)
  have hlen_sum_le : sched.b_start 2 + len_sum ≤ n := by omega
  have hlen_tot : len_sum + tail = len_blk := by omega
  let s_sum := replayPrefix valid s_blk act_sum len_sum hlen_sum_le
  let act_blk := appendAct len_sum act_sum (fun _ => none)
  have hs_end_sub : s_sum.val ⊆ (replayPrefix valid s_blk act_blk len_blk (by omega)).val := by
    rw [replayPrefix_congr_len valid s_blk act_blk hlen_tot.symm (by omega) (by omega),
        ← replayPrefix_append_val valid s_blk act_sum (fun _ => none) len_sum tail hlen_sum_le (by omega) (by omega)]
    exact replayOrd_mono valid s_sum tail (by omega)
  refine ⟨act_blk, M_law, r_out, .first st, posSets_1, R_1,
    hs_sum.trans hs_end_sub,
    hM_sum.trans (card_le_card (filter_subset_filter _ hs_end_sub)),
    hr_card, ?_, hpack, hsmall, hatom, hself, hR_nn, ?_, hpos_spec, ?_, ?_, ?_⟩
  · obtain ⟨x_out, hxa, hxb⟩ := hx_sum
    exact ⟨x_out, hxa, fun a => ⟨hs_end_sub (hxb a).1, (hxb a).2.1, (hxb a).2.2⟩⟩
  · have hsplit := routeOrdinaryLoss_append_split valid s_blk s_sum act_sum (fun _ => none)
      len_sum tail rfl hlen_sum_le (by omega) rfl
    have hnn_tail : 0 ≤ ∑ k ∈ (range tail).filter (fun _ => (none : Option (ℕ × ℕ)) = none),
        routeOrdinaryLoss valid s_sum (fun _ => none) k :=
      sum_nonneg fun k _ => routeOrdinaryLoss_nonneg valid s_sum (fun _ => none) k
    have hlen_eq : (∑ u ∈ (range len_blk).filter (fun u => act_blk u = none),
        routeOrdinaryLoss valid s_blk act_blk u) =
        ∑ u ∈ (range (len_sum + tail)).filter (fun u => act_blk u = none),
          routeOrdinaryLoss valid s_blk act_blk u := by rw [hlen_tot]
    rw [hlen_eq, ← hsplit]
    linarith only [hR_le, hnn_tail]
  · intro u hu
    dsimp only [act_blk, appendAct]
    by_cases hlt : u < len_sum
    · simp only [hlt, ↓reduceIte]; exact hact_sum u hlt
    · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hmem
      obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hmem
      have hW := (hpos_spec j hj).2 _ hju
      unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
      have hj_le : j - 1 ≤ sched.d 1 - 1 := by have := (mem_Icc.1 hj).2; omega
      have hwe := sched_w_end_le_warm_end sched hp1 hj_le (by unfold prepLevels; simp; omega)
      omega
  · rcases hdef_sum with hgood | ⟨j0, hj0, hdef0⟩
    · exact Or.inl hgood
    · exact Or.inr ⟨j0, by unfold prepLevels; simp; omega, hdef0⟩
  · intro h hh tr htr
    simp only [PreparationTrace.taggedRows, List.mem_map] at htr
    obtain ⟨z, hz, rfl⟩ := htr
    have hze := st.tagged_exponent h z.1 z.2 hz
    have hzr := hrow_sum h hh z hz
    exact ⟨rfl, hze.1, hze.2.1, hzr.1, hzr.2.1, hzr.2.2⟩

/-- Helper: `taggedRows` of a cast `PreparationTrace.next` along `a + 1 = b`. -/
lemma PreparationTrace.taggedRows_next_cast {P : ℕ → Law} {d : ℕ → ℕ} {a b : ℕ} {q_prev q_sum : Law}
    (hab : a + 1 = b) (prev : PreparationTrace P d a q_prev)
    (now : SumTrace (P b) (d b) q_sum) (merge : RetainedLevel (q_sum.combine q_prev)) (h : ℕ) :
    (hab ▸ (PreparationTrace.next prev (hab.symm ▸ now) merge) : PreparationTrace P d b merge.out).taggedRows h =
      ⟨b, d b + 1, merge.row h⟩ :: ((now.taggedRows h).map (fun z => ⟨b, z.1, z.2⟩) ++ prev.taggedRows h) := by
  subst hab; rfl

/-- Run full Preparation `p ≥ 2` inside Block `p + 1` (`[b_start (p + 1), b_end (p + 1))`):
`d p` sum levels, merge level `j = d p + 1` against `r_prev`, and ordinary tail `[warm_end p (d p), b_end (p + 1))`. -/
theorem run_prep_block_next_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound p_cut p M_start : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_sched ≤ (n : ℝ)) (hs_pos : 0 < s_real)
    (sched : BlockSchedule P n p_cut s_real)
    (hp2 : 2 ≤ p) (hpg : p ≤ sched.g)
    (G : ℕ → Finset ℕ) (s_blk : Reach P (sched.b_start (p + 1)))
    (hG1_pos : 0 < (G 1).card) (hGp_pos : 0 < (G p).card)
    (hG1_lb : sched.L 1 * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G 1).card : ℝ))
    (hGp_lb : sched.L p * ((n : ℝ) / logTwo (n : ℝ)) / 2 ≤ ((G p).card : ℝ))
    (hG_card_sum : (G p).card + (G 1).card ≤ n)
    (hG1_sub : G 1 ⊆ s_blk.val) (hGp_sub : G p ⊆ s_blk.val)
    (hG1_pos_M : ∀ z ∈ G 1, 0 < z ∧ z ≤ M_start)
    (hGp_pos_M : ∀ z ∈ G p, 0 < z ∧ z ≤ M_start)
    (hM_start : sched.D ≤ (s_blk.val.filter fun a => M_start ≤ a).card)
    {M_prev : Law} (r_prev : RetainedLevel M_prev)
    (pt_prev : PreparationTrace (originalMixtures G) sched.d (p - 1) r_prev.out)
    (hcard_prev : Fintype.card r_prev.out.A =
      poolSize ((n : ℝ) / logTwo (n : ℝ)) (sched.L (p - 1)) (if p = 2 then sched.d 1 else sched.d (p - 1) + 1))
    (hx_prev : ∃ x_p : r_prev.out.A → ℕ,
      (∀ a, r_prev.out.x a = (x_p a : ℤ)) ∧
      (∀ a, x_p a ∈ s_blk.val ∧ 0 < x_p a ∧ x_p a ≤ M_start))
    (hsmall_prev : ∀ U : Finset ℤ, U.card < sched.D →
      setMass r_prev.out.w r_prev.out.x U ≤
        16 * ((U.card : ℝ) + (canonB0 ((n : ℝ) / logTwo (n : ℝ)) (sched.L (p - 1)) : ℝ)) /
          (poolSize ((n : ℝ) / logTwo (n : ℝ)) (sched.L (p - 1)) (if p = 2 then sched.d 1 else sched.d (p - 1) + 1) : ℝ))
    (hatom_prev : ∀ z : ℤ, OriginalOuter.atom r_prev.out.w r_prev.out.x z ≤
      (canonBMult (2 * poolSize ((n : ℝ) / logTwo (n : ℝ)) (sched.L (p - 1))
          (if p = 2 then sched.d 1 else sched.d (p - 1) + 1)) : ℝ) /
        (poolSize ((n : ℝ) / logTwo (n : ℝ)) (sched.L (p - 1))
          (if p = 2 then sched.d 1 else sched.d (p - 1) + 1) : ℝ)) :
    let K_real := (n : ℝ) / logTwo (n : ℝ)
    let len_blk := sched.b_end (p + 1) - sched.b_start (p + 1)
    ∃ (act_blk : ℕ → Option (ℕ × ℕ)) (M_law : Law) (r_out : RetainedLevel M_law)
      (pt : PreparationTrace (originalMixtures G) sched.d p r_out.out)
      (posSets_p : ℕ → Finset ℕ) (R_p : ℕ → ℝ),
      let s_end := replayPrefix valid s_blk act_blk len_blk (by
        have hrg := sched.hb_range (p + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
        omega)
      s_blk.val ⊆ s_end.val ∧
      sched.D ≤ (s_end.val.filter fun a => 2 ^ (sched.d p + 1) * M_start ≤ a).card ∧
      (r_out.S.card = poolSize K_real (sched.L p) (sched.d p + 1) ∧
        Fintype.card r_out.out.A = poolSize K_real (sched.L p) (sched.d p + 1) ∧
        r_out.T ≤ 2 * poolSize K_real (sched.L p) (sched.d p + 1) ∧ r_out.eps ≤ 1e-4) ∧
      (∃ x_out : r_out.out.A → ℕ,
        (∀ a, r_out.out.x a = (x_out a : ℤ)) ∧
        (∀ a, x_out a ∈ s_end.val ∧ 0 < x_out a ∧ x_out a ≤ 2 ^ (sched.d p + 1) * M_start)) ∧
      (∀ b, canonB0 K_real (sched.L p) ≤ b →
        b ≤ max (canonB0 K_real (sched.L p)) (max sched.D ⌈128 * K_real⌉₊) →
        ¬ ∃ J : Finset (Fin r_out.T), J.card = 16 * b ∧ (J.image r_out.sample).card ≤ b) ∧
      (∀ U : Finset ℤ, U.card < sched.D →
        setMass r_out.out.w r_out.out.x U ≤
          16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) /
            (poolSize K_real (sched.L p) (sched.d p + 1) : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom r_out.out.w r_out.out.x z ≤
        (canonBMult (2 * poolSize K_real (sched.L p) (sched.d p + 1)) : ℝ) /
          (poolSize K_real (sched.L p) (sched.d p + 1) : ℝ)) ∧
      (∀ z : ℤ, OriginalOuter.atom (r_out.out.combine r_out.out).w (r_out.out.combine r_out.out).x z ≤
        2 * (1.01 : ℝ) ^ (sched.d p + 1) / (sched.L p * K_real)) ∧
      (∀ j ∈ Icc 1 (sched.d p + 1), 0 ≤ R_p j) ∧
      ((∑ j ∈ Icc 1 (sched.d p + 1), R_p j) ≤
        ∑ u ∈ (range len_blk).filter (fun u => act_blk u = none),
          routeOrdinaryLoss valid s_blk act_blk u) ∧
      (∀ j ∈ Icc 1 (sched.d p + 1),
        (posSets_p j).card = poolSize K_real (sched.L p) j ∧
        ∀ u ∈ posSets_p j, u ∈ availGates P K_real (sched.w_start p (j - 1)) (sched.w_end p (j - 1))) ∧
      (∀ u < len_blk, (act_blk u).isSome = true ↔
        sched.b_start (p + 1) + u ∈ (Icc 1 (sched.d p + 1)).biUnion posSets_p) ∧
      ((∀ j ∈ Icc 1 (sched.d p + 1), ∀ u ∈ posSets_p j,
          2 * K_real - (P.loss ⊤ u : ℝ) ≤
            thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j * K_real) ∨
        (∃ j0 < prepLevels sched.d p,
          isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
            (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0 + 1)) (j0 + 1)))) ∧
      (∀ h : ℕ, 96 ≤ 2 * h → ∀ tr ∈ pt.taggedRows h,
        tr ∈ pt_prev.taggedRows h ∨
        (tr.prep = p ∧ 1 ≤ tr.level ∧ tr.level ≤ sched.d p + 1 ∧
          tr.data.rel = (n : ℝ) ^ (-1 / 5 : ℝ) ∧
          tr.data.err ≤ 2 * (n : ℝ) ^ (-12 : ℝ) ∧
          tr.data.eps ≤
            102400 * ((tr.level : ℝ) ^ 2 * K_real /
              (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p tr.level) tr.level * sched.L p *
                canonWold K_real sched.L sched.d p tr.level)) * (R_p tr.level / K_real ^ 2) +
            386 * (1 / sched.L p ^ 2 + (n : ℝ) ^ (-1 / 10 : ℝ)))) := by
  classical
  intro K_real len_blk
  have hp : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, hpg⟩
  have hpm1 : p - 1 ∈ Icc 1 sched.g := mem_Icc.2 ⟨by omega, by omega⟩
  have hK_ge1 := K_real_ge_one_of_N0 hn
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hLp_pos := sched_L_pos sched hs_pos p hp
  have hLp_log := sched.hL_log p hp
  have hLp_ub := sched.hL_ub p hp
  have hLp_100 := sched_L_ge_pow100 sched hs_pos p hp
  have ⟨hdp_pos, hdp_lb, _, hdp_log⟩ := canonD_specs (sched.L p) hLp_100
  rw [← sched.hd_eq p hp] at hdp_pos hdp_lb hdp_log
  have hLpm1_pos := sched_L_pos sched hs_pos (p - 1) hpm1
  have hLpm1_log := sched.hL_log (p - 1) hpm1
  have hLpm1_100 := sched_L_ge_pow100 sched hs_pos (p - 1) hpm1
  have ⟨hdpm1_pos, _, _, hdpm1_log⟩ := canonD_specs (sched.L (p - 1)) hLpm1_100
  rw [← sched.hd_eq (p - 1) hpm1] at hdpm1_pos hdpm1_log
  have hL_dec : sched.L p ≤ sched.L (p - 1) := by
    have hsc := sched.hscale (p - 1) (by omega) (by omega)
    rw [show p - 1 + 1 = p by omega] at hsc
    linarith only [hsc, hLp_pos]
  set j_prev := if p = 2 then sched.d 1 else sched.d (p - 1) + 1
  have hj_prev_1 : 1 ≤ j_prev := by
    dsimp only [j_prev]
    split_ifs with h2
    · subst h2; exact hdpm1_pos
    · omega
  have hj_prev_ub : (j_prev : ℝ) ≤ 3 * logTwo (sched.L (p - 1)) + 1 := by
    dsimp only [j_prev]
    split_ifs with h2
    · subst h2; change (sched.d 1 : ℝ) ≤ 3 * logTwo (sched.L 1) + 1
      have : (sched.d 1 : ℝ) ≤ 3 * logTwo (sched.L 1) := hdpm1_log
      linarith only [this]
    · push_cast; have : (sched.d (p - 1) : ℝ) ≤ 3 * logTwo (sched.L (p - 1)) := hdpm1_log
      linarith only [this]
  set q_prev := poolSize K_real (sched.L (p - 1)) j_prev
  have hq_prev_geK : K_real ≤ (q_prev : ℝ) := by
    have h1 := poolSize_ge K_real (sched.L (p - 1)) j_prev
    have h2 : (1 : ℝ) ≤ (sched.L (p - 1)) ^ (1 / (32 * Real.sqrt (j_prev : ℝ))) :=
      Real.one_le_rpow (le_trans (by norm_num) hLpm1_100) (by positivity)
    nlinarith only [h1, h2, hK_ge1]
  have hq_prev_le_n : q_prev ≤ n := poolSize_le_n_of_sched hn hs_pos sched hpm1 hj_prev_1
  have hblk_rg := sched.hb_range (p + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
  have hD_eq := sched.hD_eq
  -- Step 1: Run the d p sum levels
  obtain ⟨act_sum, M_sum, r_sum, st_sum, posSets_sum, R_sum, hs_sum, hM_sum, hr_sum_card,
      hx_sum, _, hsmall_sum, _, _, _, hmerge_cap, hR_sum_nn, hR_sum_le, hpos_sum, hact_sum,
      hdef_sum, hrow_sum⟩ :=
    run_sum_levels_v4 (q_prev := q_prev) valid hp_cut hn hs_pos sched hp hdp_pos le_rfl
      G r_prev.out s_blk hG1_pos hGp_pos hG1_lb hGp_lb hG_card_sum hG1_sub hGp_sub hG1_pos_M hGp_pos_M
      hM_start (by rw [hcard_prev]; exact hq_prev_le_n) ⟨hq_prev_geK, hq_prev_le_n⟩ hatom_prev
  -- Step 2: Ordinary gap [warm_end p (d p - 1), w_start p (d p))
  have hw_m := sched.hw_range p hp (sched.d p) (by unfold prepLevels; split_ifs <;> omega)
  have hw_prev := sched.hw_range p hp (sched.d p - 1) (by unfold prepLevels; split_ifs <;> omega)
  have hmono_m := sched.hw_mono p hp (sched.d p - 1) (by unfold prepLevels; split_ifs <;> omega)
  have hwarm_le_w : sched.warm_end p (sched.d p - 1) ≤ sched.w_start p (sched.d p) := by
    simpa [show sched.d p - 1 + 1 = sched.d p by omega] using hmono_m
  set len_sum := sched.warm_end p (sched.d p - 1) - sched.b_start (p + 1)
  set gap := sched.w_start p (sched.d p) - sched.warm_end p (sched.d p - 1)
  have hlen_sum_le : sched.b_start (p + 1) + len_sum ≤ n := by omega
  have hpos_w_eq : sched.b_start (p + 1) + len_sum + gap = sched.w_start p (sched.d p) := by omega
  let s_sum := replayPrefix valid s_blk act_sum len_sum hlen_sum_le
  let s_gap := replayOrd valid s_sum gap (by omega)
  let s_w : Reach P (sched.w_start p (sched.d p)) := ⟨s_gap.val, hpos_w_eq ▸ s_gap.property⟩
  have hs_sum_sub_w : s_sum.val ⊆ s_w.val := replayOrd_mono valid s_sum gap (by omega)
  have hs_blk_sub_w : s_blk.val ⊆ s_w.val := hs_sum.trans hs_sum_sub_w
  have hM_w : sched.D ≤ (s_w.val.filter fun a => 2 ^ (sched.d p) * M_start ≤ a).card :=
    hM_sum.trans (card_le_card (filter_subset_filter _ hs_sum_sub_w))
  obtain ⟨x_sum, hx_sum_eq, hx_sum_props⟩ := hx_sum
  obtain ⟨x_prev, hx_prev_eq, hx_prev_props⟩ := hx_prev
  have h1_le_pow : 1 ≤ 2 ^ (sched.d p) := Nat.one_le_pow _ _ (by omega)
  have hx_sum_w : ∀ a, x_sum a ∈ s_w.val ∧ 0 < x_sum a ∧ x_sum a ≤ 2 ^ (sched.d p) * M_start :=
    fun a => ⟨hs_sum_sub_w (hx_sum_props a).1, (hx_sum_props a).2.1, (hx_sum_props a).2.2⟩
  have hx_prev_w : ∀ a, x_prev a ∈ s_w.val ∧ 0 < x_prev a ∧ x_prev a ≤ 2 ^ (sched.d p) * M_start :=
    fun a => ⟨hs_blk_sub_w (hx_prev_props a).1, (hx_prev_props a).2.1,
      (hx_prev_props a).2.2.trans (Nat.le_mul_of_pos_left M_start (by omega))⟩
  -- Step 3: Parameters for merge level j = d p + 1
  have hWold_eq : canonWold K_real sched.L sched.d p (sched.d p + 1) =
      min (poolSize K_real (sched.L p) (sched.d p) : ℝ) (q_prev : ℝ) := by
    unfold canonWold
    have h1 : ¬ (sched.d p + 1 ≤ 1) := by omega
    have h2 : ¬ (sched.d p + 1 ≤ sched.d p) := by omega
    have h3 : ¬ (p ≤ 1) := by omega
    simp [h1, h2, h3, q_prev, j_prev]
  have hWold_ge : (2 : ℝ) ^ 28 * K_real ≤ canonWold K_real sched.L sched.d p (sched.d p + 1) := by
    rw [hWold_eq, le_min_iff]
    refine ⟨?_, ?_⟩
    · have h1 := poolSize_ge K_real (sched.L p) (sched.d p)
      have h2 := rpow_pool_ge_pow28 (sched.L p) (sched.d p) hLp_pos hLp_log hdp_pos
        (by have : (sched.d p : ℝ) ≤ 3 * logTwo (sched.L p) := hdp_log; linarith only [this])
      nlinarith only [h1, h2, hK_pos]
    · have h1 := poolSize_ge K_real (sched.L (p - 1)) j_prev
      have h2 := rpow_pool_ge_pow28 (sched.L (p - 1)) j_prev hLpm1_pos hLpm1_log hj_prev_1 hj_prev_ub
      nlinarith only [h1, h2, hK_pos]
  have hWold_theta : K_real * (sched.L p) ^ (1 / (32 * Real.sqrt ((sched.d p + 1 : ℕ) : ℝ))) ≤
      canonWold K_real sched.L sched.d p (sched.d p + 1) ∨
      (K_real ≤ canonWold K_real sched.L sched.d p (sched.d p + 1) ∧ sched.L p ≤ (2 : ℝ) ^ (sched.d p + 1)) := by
    right
    refine ⟨by have : (1 : ℝ) ≤ (2 : ℝ) ^ 28 := by norm_num
               nlinarith only [hWold_ge, hK_pos, this], ?_⟩
    have hlogLp_ge1 : (1 : ℝ) ≤ logTwo (sched.L p) := le_trans (by norm_num) hLp_log
    have hmul : (2 : ℝ) ^ (71 : ℕ) * sched.L p ≤ (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (sched.d p) := by
      have h1 : (2 : ℝ) ^ (71 : ℕ) * sched.L p * 1 ≤ (2 : ℝ) ^ (71 : ℕ) * sched.L p * logTwo (sched.L p) :=
        mul_le_mul_of_nonneg_left hlogLp_ge1 (by positivity)
      have h2 : ((2 ^ 16 * 2 ^ sched.d p : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (sched.d p) := by
        push_cast; ring
      linarith only [h1, hdp_lb, h2]
    have hpow : (2 : ℝ) ^ (sched.d p) ≤ (2 : ℝ) ^ (sched.d p + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [hmul, hpow, hLp_pos]
  have hs0_le : (canonB0 K_real (sched.L p) : ℝ) ≤ 2 * (K_real / sched.L p ^ 2) := by
    have hKL2 := sched_L_sq_le_K_real hn hs_pos sched hp
    have hge1 : 1 ≤ K_real / sched.L p ^ 2 := (one_le_div (by positivity)).2 hKL2
    have hle := canonB0_le K_real (sched.L p) hK_pos.le hLp_pos
    linarith only [hle, hge1]
  have hsmall_p_w : ∀ U : Finset ℤ, U.card < ⌈128 * K_real⌉₊ + 1 →
      setMass r_sum.out.w r_sum.out.x U ≤
        16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) /
          canonWold K_real sched.L sched.d p (sched.d p + 1) := by
    intro U hU
    refine (hsmall_sum U (by rw [hD_eq]; omega)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by linarith only [hWold_ge, hK_pos])
    rw [hWold_eq]; exact min_le_left _ _
  have hsmall_q_w : ∀ U : Finset ℤ, U.card < ⌈128 * K_real⌉₊ + 1 →
      setMass r_prev.out.w r_prev.out.x U ≤
        16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) /
          canonWold K_real sched.L sched.d p (sched.d p + 1) := by
    intro U hU
    refine (hsmall_prev U (by rw [hD_eq]; omega)).trans ?_
    have hb0 : (canonB0 K_real (sched.L (p - 1)) : ℝ) ≤ (canonB0 K_real (sched.L p) : ℝ) := by
      exact_mod_cast canonB0_anti K_real (sched.L p) (sched.L (p - 1)) hK_pos.le hLp_pos hL_dec
    have hnum : 16 * ((U.card : ℝ) + (canonB0 K_real (sched.L (p - 1)) : ℝ)) ≤
        16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) := by linarith only [hb0]
    have hq_pos : (0 : ℝ) < (q_prev : ℝ) := by linarith only [hq_prev_geK, hK_pos]
    have hW_pos : 0 < canonWold K_real sched.L sched.d p (sched.d p + 1) := by linarith only [hWold_ge, hK_pos]
    have hstep1 := div_le_div_of_nonneg_right hnum hq_pos.le
    have hstep2 : 16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) / (q_prev : ℝ) ≤
        16 * ((U.card : ℝ) + (canonB0 K_real (sched.L p) : ℝ)) /
          canonWold K_real sched.L sched.d p (sched.d p + 1) :=
      div_le_div_of_nonneg_left (by positivity) hW_pos (by rw [hWold_eq]; exact min_le_right _ _)
    exact hstep1.trans hstep2
  have hcard_rsum : Fintype.card r_sum.out.A ≤ n := by
    rw [hr_sum_card.2.1]; exact poolSize_le_n_of_sched hn hs_pos sched hp hdp_pos
  have hcard_rprev : Fintype.card r_prev.out.A ≤ n := by rw [hcard_prev]; exact hq_prev_le_n
  -- Call run_level_v4 for merge level j = d p + 1
  obtain ⟨act_m, r_m, posSet_m, R_ord_m, hs_m, hM_m, hr_m_card, hR_ord_m, hpos_m, hdef_m,
      hx_m, hpack_m, hsmall_m, hatom_m, _, hself_m, _, hrow_m⟩ :=
    run_level_v4 (p_cut := p_cut) (j := sched.d p + 1) (M := 2 ^ (sched.d p) * M_start) (q_prev := q_prev)
      (L_p := sched.L p) (Wold := canonWold K_real sched.L sched.d p (sched.d p + 1))
      (s₀_step := (canonB0 K_real (sched.L p) : ℝ)) (δ_merge := 1)
      valid (sched.w_start p (sched.d p)) (sched.w_end p (sched.d p)) (sched.warm_end p (sched.d p))
      ⟨hw_m.2.1, hw_m.2.2.1, hw_m.2.2.2.trans hblk_rg.2.2, hp_cut⟩
      s_w r_sum.out r_prev.out r_prev.out x_sum x_prev hx_sum_eq hx_prev_eq
      hcard_rsum hcard_rprev hcard_rprev hn hLp_pos hLp_log hLp_ub (by omega)
      (by push_cast; have : (sched.d p : ℝ) ≤ 3 * logTwo (sched.L p) := hdp_log; linarith only [this])
      hWold_ge hWold_theta (Nat.cast_nonneg _) hs0_le ⟨hq_prev_geK, hq_prev_le_n⟩
      (by simpa [targetWinSize] using sched.hw_card p hp (sched.d p) (by unfold prepLevels; split_ifs <;> omega))
      (by simpa [hD_eq] using sched.hwarm_card p hp (sched.d p) (by unfold prepLevels; split_ifs <;> omega))
      (by simpa [hD_eq] using hM_w) hx_sum_w hx_prev_w hsmall_p_w hsmall_q_w
      (by simpa [Nat.add_sub_cancel] using hmerge_cap hp2 rfl)
      (by norm_num) (Or.inr rfl) hatom_prev
  -- Step 4: Glue act_sum ++ gap(none) ++ act_m ++ tail(none)
  set len_m := sched.warm_end p (sched.d p) - sched.w_start p (sched.d p)
  set tail := sched.b_end (p + 1) - sched.warm_end p (sched.d p)
  let act_mt := appendAct len_m act_m (fun _ => none)
  let act_gmt := appendAct gap (fun _ => none) act_mt
  let act_blk := appendAct len_sum act_sum act_gmt
  have hlen_tot : len_sum + (gap + (len_m + tail)) = len_blk := by omega
  let s_m_end := replayPrefix valid s_w act_m len_m (by omega)
  have hs_m_sub_end : s_m_end.val ⊆ (replayPrefix valid s_blk act_blk len_blk (by omega)).val := by
    rw [replayPrefix_congr_len valid s_blk act_blk hlen_tot.symm (by omega) (by omega),
        ← replayPrefix_append_val valid s_blk act_sum act_gmt len_sum (gap + (len_m + tail))
          hlen_sum_le (by omega) (by omega),
        ← replayPrefix_append_val valid s_sum (fun _ => none) act_mt gap (len_m + tail)
          (by omega) (by omega) (by omega),
        replayPrefix_cast_val valid hpos_w_eq (replayPrefix valid s_sum (fun _ => none) gap (by omega)) s_w rfl act_mt (by omega) (by omega),
        ← replayPrefix_append_val valid s_w act_m (fun _ => none) len_m tail
          (by omega) (by omega) (by omega)]
    exact replayOrd_mono valid s_m_end tail (by omega)
  -- Build PreparationTrace for p = (p - 1) + 1
  have hp_eq : p - 1 + 1 = p := by omega
  let pt_raw : PreparationTrace (originalMixtures G) sched.d (p - 1 + 1) r_m.out :=
    .next pt_prev (hp_eq.symm ▸ st_sum) r_m
  let pt : PreparationTrace (originalMixtures G) sched.d p r_m.out := hp_eq ▸ pt_raw
  let posSets_p : ℕ → Finset ℕ := fun j => if j = sched.d p + 1 then posSet_m else posSets_sum j
  let R_p : ℕ → ℝ := fun j => if j = sched.d p + 1 then R_ord_m else R_sum j
  refine ⟨act_blk, _, r_m, pt, posSets_p, R_p,
    hs_blk_sub_w.trans (hs_m.trans hs_m_sub_end),
    ?_, hr_m_card, ?_, fun b hb1 hb2 => hpack_m b hb1 (by rw [hD_eq] at hb2; omega),
    fun U hU => hsmall_m U (by rw [hD_eq] at hU; omega), hatom_m, hself_m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hM2 : sched.D ≤ (s_m_end.val.filter fun a => 2 ^ (sched.d p + 1) * M_start ≤ a).card := by
      rw [pow_succ', mul_assoc, hD_eq]; exact hM_m
    exact hM2.trans (card_le_card (filter_subset_filter _ hs_m_sub_end))
  · obtain ⟨x_out, hxa, hxb⟩ := hx_m
    refine ⟨x_out, hxa, fun a => ?_⟩
    rw [pow_succ', mul_assoc]
    exact ⟨hs_m_sub_end (hxb a).1, (hxb a).2.1, (hxb a).2.2⟩
  · intro j hj
    dsimp only [R_p]
    split_ifs with hjm
    · exact hR_ord_m.1
    · exact hR_sum_nn j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
  · rw [show Icc 1 (sched.d p + 1) = insert (sched.d p + 1) (Icc 1 (sched.d p)) by
          ext x; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    have hsum_prev : ∑ j ∈ Icc 1 (sched.d p), R_p j = ∑ j ∈ Icc 1 (sched.d p), R_sum j := by
      apply sum_congr rfl; intro j hj
      have hne : j ≠ sched.d p + 1 := by have := (mem_Icc.1 hj).2; omega
      simp [R_p, hne]
    rw [hsum_prev]; simp only [R_p, ↓reduceIte]
    have hlen_eq : (∑ u ∈ (range len_blk).filter (fun u => act_blk u = none),
        routeOrdinaryLoss valid s_blk act_blk u) =
        ∑ u ∈ (range (len_sum + (gap + (len_m + tail)))).filter (fun u => act_blk u = none),
          routeOrdinaryLoss valid s_blk act_blk u := by rw [hlen_tot]
    have hsp1 := routeOrdinaryLoss_append_split valid s_blk s_sum act_sum act_gmt
      len_sum (gap + (len_m + tail)) rfl hlen_sum_le (by omega) rfl
    have hsp2 := routeOrdinaryLoss_append_split valid s_sum s_w (fun _ => none) act_mt
      gap (len_m + tail) hpos_w_eq.symm (by omega) (by omega) rfl
    have hsp3 := routeOrdinaryLoss_append_split valid s_w s_m_end act_m (fun _ => none)
      len_m tail rfl (by omega) (by omega) rfl
    have hnn_gap : 0 ≤ ∑ k ∈ (range gap).filter (fun _ => (none : Option (ℕ × ℕ)) = none),
        routeOrdinaryLoss valid s_sum (fun _ => none) k :=
      sum_nonneg fun k _ => routeOrdinaryLoss_nonneg valid s_sum (fun _ => none) k
    have hnn_tail : 0 ≤ ∑ k ∈ (range tail).filter (fun _ => (none : Option (ℕ × ℕ)) = none),
        routeOrdinaryLoss valid s_m_end (fun _ => none) k :=
      sum_nonneg fun k _ => routeOrdinaryLoss_nonneg valid s_m_end (fun _ => none) k
    rw [hlen_eq, ← hsp1, ← hsp2, ← hsp3]
    linarith only [hR_sum_le, hR_ord_m.2, hnn_gap, hnn_tail]
  · intro j hj
    dsimp only [posSets_p]
    split_ifs with hjm
    · subst hjm; simp only [Nat.add_sub_cancel]; exact ⟨hpos_m.1, hpos_m.2.1⟩
    · exact hpos_sum j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩)
  · intro u hu
    have hbi : (Icc 1 (sched.d p + 1)).biUnion posSets_p =
        posSet_m ∪ (Icc 1 (sched.d p)).biUnion posSets_sum := by
      rw [show Icc 1 (sched.d p + 1) = insert (sched.d p + 1) (Icc 1 (sched.d p)) by
            ext x; simp only [mem_Icc, mem_insert]; omega, biUnion_insert]
      congr 1
      · simp [posSets_p]
      · apply biUnion_congr rfl; intro j hj
        have hne : j ≠ sched.d p + 1 := by have := (mem_Icc.1 hj).2; omega
        simp [posSets_p, hne]
    rw [hbi, mem_union]
    dsimp only [act_blk, appendAct]
    by_cases h1 : u < len_sum
    · simp only [h1, ↓reduceIte, hact_sum u h1]
      refine ⟨Or.inr, ?_⟩
      rintro (hm | hsum)
      · exfalso
        have hW := hpos_m.2.1 _ hm
        unfold availGates at hW; rw [mem_filter, mem_Ico] at hW; omega
      · exact hsum
    · simp only [h1, ↓reduceIte]
      dsimp only [act_gmt, appendAct]
      by_cases h2 : u - len_sum < gap
      · simp only [h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
        refine ⟨?_, ?_⟩
        · intro hm; have hW := hpos_m.2.1 _ hm
          unfold availGates at hW; rw [mem_filter, mem_Ico] at hW; omega
        · intro hsum; obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hsum
          have hW := (hpos_sum j hj).2 _ hju
          unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
          have hwe := sched_w_end_le_warm_end (a := j - 1) (b := sched.d p - 1) sched hp (by have := (mem_Icc.1 hj).2; omega)
            (by unfold prepLevels; split_ifs <;> omega)
          omega
      · simp only [h2, ↓reduceIte]
        dsimp only [act_mt, appendAct]
        by_cases h3 : u - len_sum - gap < len_m
        · simp only [h3, ↓reduceIte]
          have heq : sched.b_start (p + 1) + u = sched.w_start p (sched.d p) + (u - len_sum - gap) := by omega
          rw [heq, hpos_m.2.2 (u - len_sum - gap) h3]
          refine ⟨Or.inl, ?_⟩
          rintro (hm | hsum)
          · exact hm
          · exfalso
            obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hsum
            have hW := (hpos_sum j hj).2 _ hju
            unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
            have hwe := sched_w_end_le_warm_end (a := j - 1) (b := sched.d p - 1) sched hp (by have := (mem_Icc.1 hj).2; omega)
              (by unfold prepLevels; split_ifs <;> omega)
            omega
        · simp only [h3, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
          refine ⟨?_, ?_⟩
          · intro hm; have hW := hpos_m.2.1 _ hm
            unfold availGates at hW; rw [mem_filter, mem_Ico] at hW; omega
          · intro hsum; obtain ⟨j, hj, hju⟩ := mem_biUnion.1 hsum
            have hW := (hpos_sum j hj).2 _ hju
            unfold availGates at hW; rw [mem_filter, mem_Ico] at hW
            have hwe := sched_w_end_le_warm_end (a := j - 1) (b := sched.d p - 1) sched hp (by have := (mem_Icc.1 hj).2; omega)
              (by unfold prepLevels; split_ifs <;> omega)
            omega
  · rcases hdef_sum with hgood_s | ⟨j0, hj0, hdef0⟩
    · rcases hdef_m with hgood_m | hdef_merge
      · left; intro j hj u hu
        dsimp only [posSets_p] at hu
        split_ifs at hu with hjm
        · subst hjm; exact hgood_m u hu
        · exact hgood_s j (mem_Icc.2 ⟨(mem_Icc.1 hj).1, by have := (mem_Icc.1 hj).2; omega⟩) u hu
      · right; exact ⟨sched.d p, by unfold prepLevels; split_ifs <;> omega, hdef_merge⟩
    · right; exact ⟨j0, by unfold prepLevels; split_ifs <;> omega, hdef0⟩
  · intro h hh tr htr
    have hpt_rows : pt.taggedRows h =
        ⟨p, sched.d p + 1, r_m.row h⟩ ::
          ((st_sum.taggedRows h).map (fun z => ⟨p, z.1, z.2⟩) ++ pt_prev.taggedRows h) :=
      PreparationTrace.taggedRows_next_cast hp_eq pt_prev st_sum r_m h
    rw [hpt_rows, List.mem_cons, List.mem_append, List.mem_map] at htr
    rcases htr with rfl | ⟨z, hz, rfl⟩ | hprev
    · right
      have hrm := hrow_m h hh
      refine ⟨rfl, by dsimp; omega, le_rfl, hrm.1, hrm.2.1, ?_⟩
      simpa [R_p] using hrm.2.2
    · right
      have hze := st_sum.tagged_exponent h z.1 z.2 hz
      have hzr := hrow_sum h hh z hz
      have hne : z.1 ≠ sched.d p + 1 := by omega
      refine ⟨rfl, hze.1, by dsimp; have := hze.2.1; omega, hzr.1, hzr.2.1, ?_⟩
      simpa [R_p, hne] using hzr.2.2
    · exact Or.inl hprev

end
end MultiplicationBudget.RollingFourier
