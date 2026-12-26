module
public import RollingFourier.GlobalAccounting
public import SameTraceOriginal
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags WeightedSinc DiscreteFourier
open scoped NNReal
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
private lemma two_pow_mono_real {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h
/-- Original five conclusions on the real interleaved SECOND-TERM block schedule.
    The general arbitrary-preparation existence quantifier is not asserted. -/
theorem global_original_one_v4 {K : Type} [Field K] [CharZero K]
    {P : Route K} {n bound r p_cut : ℕ} {s_real : ℝ}
    (valid : P.Valid bound n) (hp_cut : p_cut ≤ n)
    (hn : N₀_global ≤ (n : ℝ)) (hs_lo : S₀_global ≤ s_real)
    (hs_hi : s_real ≤ logTwo n / 8)
    (hr_budget : r + ∑ j ∈ range n, P.loss ⊤ j ≤ CutRanks.totalCost n)
    (hp_cut_eq : p_cut = n - ⌊s_real * ((n : ℝ) / logTwo n)⌋₊)
    (ha_lo : 8 * s_real ≤
      (logTwo n - logTwo (logTwo n) -
        ((CutRanks.totalCost n - r : ℕ) : ℝ) / ((n : ℝ) / logTwo n) ^ 2) +
      ((CutRanks.totalCost n - r - ∑ j ∈ range p_cut, P.loss ⊤ j : ℕ) : ℝ) /
        ((n : ℝ) / logTwo n) ^ 2)
    (sched : BlockSchedule P n p_cut s_real)
    (s₀ : Reach P 0) :
    let t := logTwo (n : ℝ)
    let K_real := (n : ℝ) / t
    ∃ (act : ℕ→Option (ℕ×ℕ)) (G : ℕ→Finset ℕ) (posSets : ℕ→ℕ→Finset ℕ)
      (M : Law) (r_g : RetainedLevel M) (s_end : Reach P p_cut),
      let end_pos := sched.b_end (sched.g+1)
      let R := (∑ u ∈ (range end_pos).filter (fun u=>act u=none),routeOrdinaryLoss valid s₀ act u)/K_real^2
      let B := fun p=>∃ j0 < prepLevels sched.d p,
        isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
         (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0+1)) (j0+1))
      let η:=canonCExp*(1/(Real.log (sched.L sched.g)/Real.log 2)^3+
        (Real.log (sched.L sched.g)/Real.log 2)/sched.L sched.g+
        sched.L 1*(Real.log (sched.L 1)/Real.log 2)*(n:ℝ)^(-1/10:ℝ))
      (∀ u<end_pos,(act u).isSome=true ↔ u∈actualSampling sched.g sched.d posSets) ∧
      (∀ a,∃ x:ℕ, r_g.out.x a=(x:ℤ) ∧ x∈s_end.val ∧ 0<x) ∧
      (↑(indices sched.g):Set ℕ).PairwiseDisjoint G ∧
      ((n:ℝ)/2≤((sourceUnionOne sched.g G).card:ℝ)) ∧
      (∀ a:ℤ,OriginalOuter.atom (sampleWeight r_g.out.w (2^16)) (samples r_g.out.x (2^16)) a ≤
        (2:ℝ)^(η*(R+1))*((2:ℝ)^62*(t/(sourceUnionOne sched.g G).card)*
        (2:ℝ)^(-target (sourceUnionOne sched.g G) t)+(n:ℝ)^(-8:ℝ))) ∧
      (∀ U:Finset ℤ,(U.card:ℝ)≤128*K_real→setMass r_g.out.w r_g.out.x U≤(1:ℝ)/1000) ∧
      (∀ z:ℤ,OriginalOuter.atom (r_g.out.combine r_g.out).w (r_g.out.combine r_g.out).x z≤
        1/(K_real*(sched.L sched.g)^(9/10:ℝ))) ∧
      samplingCharge (actualSampling sched.g sched.d posSets) (fun u=>(P.loss ⊤ u:ℝ)) K_real ≤
        absCJ*(1+(originalDefScale sched.g sched.L B)^(1/20:ℝ)) ∧
      ∀ p∈Icc 1 sched.g,(((Icc 1 (prepLevels sched.d p)).biUnion (posSets p)).card:ℝ)≤
        644*K_real*(sched.L p)^(1/20:ℝ) := by
  classical
  intro t K_real
  set v := logTwo t
  have hn_sched : N₀_sched ≤ (n : ℝ) := N₀_global_ge_sched.trans hn
  have hn_1000 : (2 : ℝ) ^ (1000 : ℕ) ≤ (n : ℝ) := N₀_global_ge_pow1000.trans hn
  have hs_410 : (2 : ℝ) ^ (410 : ℕ) ≤ s_real := S₀_global_ge_pow410.trans hs_lo
  have hs_pos : 0 < s_real := lt_of_lt_of_le (by positivity) hs_410
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨ht_ge1000, hv_nn, _, hK_ge1, h2t_K, ht_le_n0, ht_2560, _⟩ := global_log_bounds hn hs_lo hs_hi
  have ht_pos : 0 < t := by linarith only [ht_ge1000]
  have hK_pos : 0 < K_real := by linarith only [hK_ge1]
  have hD_le : (sched.D : ℝ) ≤ 128 * K_real + 2 := by
    rw [sched.hD_eq]; push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 128 * K_real)]
  -- 1. Interleaved replay across Blocks 1..g
  obtain ⟨act, G, idx, H_hold, M_cur, M_law, r_g, pt, posSets, R_all,
      hpos_spec, hact_isSome, hdisj_idx, hdisj_H, hunion_ord, hH_card, hG_spec,
      hdisj_G, hG_card_n, hM_cur, hr_card, hx_out_ex, _, hsmall_g, _, hself_g,
      hR_nn, hR_tot_raw, hdef_dich, hrow_spec⟩ :=
    interleaved_replay_prefix_v4 valid hp_cut hn_sched hs_pos sched s₀ sched.hg_ge le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hdisj_idx hdisj_H hunion_ord hG_spec hdisj_G hG_card_n
  set end_pos := sched.b_end (sched.g + 1)
  have hend_le_pcut : end_pos ≤ p_cut := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.2
  let hs_end_b := replayPrefix valid s₀ act end_pos (by omega)
  let s_tail := replayOrd valid hs_end_b (p_cut - end_pos) (by omega)
  let s_pcut : Reach P p_cut :=
    ⟨s_tail.val, by simpa only [show 0 + end_pos + (p_cut - end_pos) = p_cut by omega] using s_tail.property⟩
  have hs_end_sub_pcut : hs_end_b.val ⊆ s_pcut.val := replayOrd_mono valid hs_end_b (p_cut - end_pos) (by omega)
  -- 2. Global Sample P_all and Barriers
  obtain ⟨P_all, hPall_s, hPall_img, hPall_ord, hPall_c_le, hPall_diff_eq, hbarrier_part⟩ :=
    build_global_sample_v4 valid hp_cut sched s₀ act G idx H_hold hunion_ord (fun p hp => (hG_spec p hp).1)
  have hloss_cut : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 ≤ t - v - 8 * s_real := by
    have hsub_le : ∑ j ∈ range p_cut, P.loss ⊤ j ≤ CutRanks.totalCost n - r :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono hp_cut)).trans (by omega)
    have hcast : ((CutRanks.totalCost n - r - ∑ j ∈ range p_cut, P.loss ⊤ j : ℕ) : ℝ) =
        ((CutRanks.totalCost n - r : ℕ) : ℝ) - ∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ) := by
      rw [Nat.cast_sub hsub_le, Nat.cast_sum]
    rw [hcast] at ha_lo
    have : ((CutRanks.totalCost n - r : ℕ) : ℝ) / K_real ^ 2 -
        (((CutRanks.totalCost n - r : ℕ) : ℝ) - ∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 =
        (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) / K_real ^ 2 := by ring
    linarith only [ha_lo, this]
  -- 8. Prove n / 2 ≤ |(sourceUnionOne g G)|
  have hP_card_ge : (n : ℝ) / 2 ≤ ((sourceUnionOne sched.g G).card : ℝ) := by
    rw [← hPall_img, Finset.card_image_of_injOn P_all.separate]
    have htk : t * K_real = (n : ℝ) := mul_div_cancel₀ _ ht_pos.ne'
    have hav_ge : (3 : ℝ) * (n : ℝ) / 4 ≤ ((availGates P K_real sched.D p_cut).card : ℝ) := by
      have hbad_le : ((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card * (128 * K_real) ≤
          ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) := by
        set B := (Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)
        calc (B.card : ℝ) * (128 * K_real)
          _ = ∑ _i ∈ B, (128 * K_real) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ B, (P.loss ⊤ i : ℝ) := Finset.sum_le_sum fun i hi => le_of_lt (not_le.1 (mem_filter.1 hi).2)
          _ ≤ ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 (mem_filter.1 hi).1).2) (fun _ _ _ => Nat.cast_nonneg _)
      have hloss_le_t : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) ≤ t * K_real ^ 2 :=
        (div_le_iff₀ (by positivity)).1 (by linarith only [hloss_cut, hv_nn, hs_pos])
      have hbad_r : (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) ≤ (n : ℝ) / 128 := by
        have h1 : (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) * (128 * K_real) ≤
            (n : ℝ) * K_real := by
          have htk2 : t * K_real ^ 2 = (n : ℝ) * K_real := by rw [sq, ← mul_assoc, htk]
          linarith only [hbad_le, hloss_le_t, htk2]
        nlinarith only [h1, hK_pos]
      have hD_le_pcut : sched.D ≤ p_cut := by
        have h1 := sched.hb_range 1 (mem_Icc.2 ⟨le_rfl, by have := sched.hg_ge; omega⟩); omega
      have hpcut_ge : (7 : ℝ) * (n : ℝ) / 8 ≤ (p_cut : ℝ) := by
        have hfl : (⌊s_real * K_real⌋₊ : ℝ) ≤ s_real * K_real := Nat.floor_le (by positivity)
        have hsK : s_real * K_real ≤ (n : ℝ) / 8 := by nlinarith only [hs_hi, htk, hK_pos]
        have hle_n_r : (⌊s_real * K_real⌋₊ : ℝ) ≤ (n : ℝ) := hfl.trans (by linarith only [hsK, show (0 : ℝ) ≤ (n : ℝ) by positivity])
        have hle_n : ⌊s_real * K_real⌋₊ ≤ n := by exact_mod_cast hle_n_r
        rw [hp_cut_eq, Nat.cast_sub hle_n]; linarith only [hfl, hsK]
      have hD_small : (sched.D : ℝ) ≤ (n : ℝ) / 16 := by
        have h1 : 128 * K_real ≤ (n : ℝ) / 20 := by nlinarith only [ht_2560, htk, hK_pos]
        have h1000 : (1000 : ℝ) ≤ (n : ℝ) := (le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (two_pow_mono_real (by omega))).trans hn_1000
        linarith only [hD_le, h1, h1000]
      have hsplit := Finset.card_filter_add_card_filter_not (s := Ico sched.D p_cut) (fun i => (P.loss ⊤ i : ℝ) ≤ 128 * K_real)
      have hsplit_r : ((availGates P K_real sched.D p_cut).card : ℝ) +
          (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) =
          (p_cut : ℝ) - (sched.D : ℝ) := by
        have hnat : (availGates P K_real sched.D p_cut).card +
            ((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card = p_cut - sched.D := by
          simpa [availGates, Nat.card_Ico] using hsplit
        have hcast : ((availGates P K_real sched.D p_cut).card : ℝ) +
            (((Ico sched.D p_cut).filter (fun i => ¬ (P.loss ⊤ i : ℝ) ≤ 128 * K_real)).card : ℝ) =
            ((p_cut - sched.D : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hD_le_pcut]
      linarith only [hsplit_r, hbad_r, hpcut_ge, hD_small]
    set S_samp := (Icc 1 sched.g).biUnion (fun p => (Icc 1 (prepLevels sched.d p)).biUnion (posSets p))
    set S_rem := availGates P K_real (sched.b_start (sched.g + 1)) (sched.b_end (sched.g + 1))
    have hdiff_sub : availGates P K_real sched.D p_cut \ P_all.s ⊆ S_rem ∪ H_hold ∪ S_samp := by
      intro u hu; rw [mem_sdiff] at hu
      have hav := hu.1; rw [← (block_available_partition sched).2] at hav
      obtain ⟨p, hp, hpu⟩ := mem_biUnion.1 hav
      by_cases hpg : p = sched.g + 1
      · subst hpg; exact mem_union_left _ (mem_union_left _ hpu)
      · have hp_le : p ∈ Icc 1 sched.g := mem_Icc.2 ⟨(mem_Icc.1 hp).1, by have := (mem_Icc.1 hp).2; omega⟩
        have hu_lt_end : u < end_pos := by
          have h1 := sched_b_end_le_b_start sched (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega) le_rfl
          have h2 := (sched.hb_range (sched.g + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)).2.1
          unfold availGates at hpu; rw [mem_filter, mem_Ico] at hpu; omega
        cases hact_u : act u with
        | none =>
          have hord : u ∈ ((Icc 1 sched.g).biUnion (fun q => availGates P K_real (sched.b_start q) (sched.b_end q))).filter
              (fun x => act x = none) := mem_filter.2 ⟨mem_biUnion.2 ⟨p, hp_le, hpu⟩, hact_u⟩
          rw [← hunion_ord] at hord
          rcases mem_union.1 hord with hbi | hH
          · exact absurd (hPall_s.symm ▸ hbi) hu.2
          · exact mem_union_left _ (mem_union_right _ hH)
        | some _ =>
          have hsome : (act u).isSome = true := by rw [hact_u]; rfl
          exact mem_union_right _ ((hact_isSome u hu_lt_end).1 hsome)
    have hrem_le : (S_rem.card : ℝ) ≤ (n : ℝ) / 16 := by
      have hc : (S_rem.card : ℝ) = (sched.rem_size : ℝ) := by exact_mod_cast sched.hb_rem_card
      have hrub : (sched.rem_size : ℝ) ≤ s_real * K_real / 16 := sched.hrem_ub
      nlinarith only [hc, hrub, hs_hi, htk, hK_pos]
    have hH_le : (H_hold.card : ℝ) ≤ (n : ℝ) / 16 := by
      have h1 : (H_hold.card : ℝ) ≤ (sched.D : ℝ) := by exact_mod_cast hH_card.le
      have h3 : 128 * K_real ≤ (n : ℝ) / 20 := by nlinarith only [ht_2560, htk, hK_pos]
      have h1000 : (1000 : ℝ) ≤ (n : ℝ) := (le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ)) (two_pow_mono_real (by omega))).trans hn_1000
      linarith only [h1, hD_le, h3, h1000]
    have hS_samp_le : (S_samp.card : ℝ) ≤ (n : ℝ) / 16 := by
      have hnat : S_samp.card ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (posSets p j).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_biUnion_le)
      have hc1 : (S_samp.card : ℝ) ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ) := by
        have hcast : (S_samp.card : ℝ) ≤ ∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), ((posSets p j).card : ℝ) := by exact_mod_cast hnat
        exact hcast.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j hj => by rw [(hpos_spec p hp j hj).1])
      have hc2 : (∑ p ∈ Icc 1 sched.g, ∑ j ∈ Icc 1 (prepLevels sched.d p), (poolSize K_real (sched.L p) j : ℝ)) ≤
          ∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) * K_real :=
        Finset.sum_le_sum fun p hp => block_sampling_card_le hn_sched hs_pos sched hp
      have hL1_le_t : sched.L 1 ≤ t := by
        have h1 := sched.hL_eq 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)
        have hN1 : (sched.N_block 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := sched.hN1_half; omega : sched.N_block 1 ≤ n)
        rw [h1, div_le_iff₀ hK_pos]; linarith only [hN1, htk]
      have hgeom : (∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ)) ≤ 6 * t ^ (1 / 2 : ℝ) := by
        have hL_dec : ∀ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) ≤
            (sched.L 1) ^ (1 / 2 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ (p - 1) := by
          intro p hp
          have hp1 := (mem_Icc.1 hp).1; have hpg := (mem_Icc.1 hp).2
          have hL_pow : sched.L p ≤ sched.L 1 * (2 / 3 : ℝ) ^ (p - 1) := by
            clear hp
            induction p with
            | zero => omega
            | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have h1 := ihm (by omega) (by omega)
                have h2 := sched.hscale m (by omega) (by omega)
                have h3 : sched.L (m + 1) ≤ (2 / 3 : ℝ) * sched.L m := by linarith only [h2]
                have hpow : (2 / 3 : ℝ) ^ (m + 1 - 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (m - 1) := by
                  rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
                rw [hpow]; nlinarith only [h1, h3]
          have h1 := Real.rpow_le_rpow (sched_L_pos sched hs_pos p hp).le hL_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [Real.mul_rpow (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
              mul_comm ((p - 1 : ℕ) : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.rpow_natCast] at h1
          exact h1
        have hr_lt : (2 / 3 : ℝ) ^ (1 / 2 : ℝ) < 5 / 6 := by
          have h2 := Real.rpow_lt_rpow (by norm_num) (show (2 / 3 : ℝ) < (5 / 6 : ℝ) ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 6)] at h2; simpa using h2
        calc ∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ)
          _ ≤ ∑ p ∈ Icc 1 sched.g, (sched.L 1) ^ (1 / 2 : ℝ) * ((5 / 6 : ℝ)) ^ (p - 1) :=
              Finset.sum_le_sum fun p hp => (hL_dec p hp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hr_lt.le _) (Real.rpow_nonneg (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le _))
          _ = (sched.L 1) ^ (1 / 2 : ℝ) * ∑ p ∈ Icc 1 sched.g, (5 / 6 : ℝ) ^ (p - 1) := by rw [← Finset.mul_sum]
          _ ≤ (sched.L 1) ^ (1 / 2 : ℝ) * 6 := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le _)
              have hsum_eq : ∑ p ∈ Icc 1 sched.g, (5 / 6 : ℝ) ^ (p - 1) = ∑ k ∈ range sched.g, (5 / 6 : ℝ) ^ k := by
                apply Finset.sum_bij (fun p _ => p - 1)
                · intro p hp; rw [mem_Icc] at hp; rw [mem_range]; omega
                · intro p₁ hp₁ p₂ hp₂ heq; rw [mem_Icc] at hp₁ hp₂; omega
                · intro k hk; rw [mem_range] at hk; exact ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
              rw [hsum_eq, geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) sched.g]
          _ ≤ 6 * t ^ (1 / 2 : ℝ) := by
              have h1 := Real.rpow_le_rpow (sched_L_pos sched hs_pos 1 (mem_Icc.2 ⟨le_rfl, sched.hg_ge⟩)).le hL1_le_t (by norm_num : (0 : ℝ) ≤ 1 / 2)
              linarith only [h1]
      have h6t : 6 * t ^ (1 / 2 : ℝ) ≤ t / 16 := by
        have ht_big : (96 : ℝ) ^ (2 : ℕ) ≤ t := by
          have h3 : (2 : ℝ) ^ (410 : ℕ) ≤ t / 8 := hs_410.trans hs_hi
          have h96 : (96 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (410 : ℕ) := le_trans (by norm_num : (96 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (14 : ℕ)) (two_pow_mono_real (by omega))
          have h96_t : (96 : ℝ) ^ (2 : ℕ) ≤ t / 8 := h96.trans h3
          linarith only [h96_t]
        have ht_half : (96 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
          have ha := Real.rpow_le_rpow (by positivity) ht_big (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 96)] at ha; simpa using ha
        have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht_pos]; norm_num
        nlinarith only [ht_half, hsq, Real.rpow_pos_of_pos ht_pos (1 / 2 : ℝ)]
      have hprod : (∑ p ∈ Icc 1 sched.g, (sched.L p) ^ (1 / 2 : ℝ) * K_real) ≤ (t / 16) * K_real := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hgeom.trans h6t) hK_pos.le
      nlinarith only [hc1, hc2, hprod, htk]
    have hPall_sub_av : P_all.s ⊆ availGates P K_real sched.D p_cut := fun u hu => (hPall_ord u hu).1
    have hcard_sdiff : (availGates P K_real sched.D p_cut).card - P_all.s.card ≤
        S_rem.card + H_hold.card + S_samp.card := by
      rw [← Finset.card_sdiff_of_subset hPall_sub_av]
      calc _ ≤ (S_rem ∪ H_hold ∪ S_samp).card := Finset.card_le_card hdiff_sub
        _ ≤ (S_rem ∪ H_hold).card + S_samp.card := Finset.card_union_le _ _
        _ ≤ _ := by linarith [Finset.card_union_le S_rem H_hold]
    have hcard_sdiff_r : ((availGates P K_real sched.D p_cut).card : ℝ) - (P_all.s.card : ℝ) ≤
        (S_rem.card : ℝ) + (H_hold.card : ℝ) + (S_samp.card : ℝ) := by
      rw [← Nat.cast_sub (Finset.card_le_card hPall_sub_av)]; exact_mod_cast hcard_sdiff
    linarith only [hav_ge, hcard_sdiff_r, hrem_le, hH_le, hS_samp_le]

  have hLbig : ∀ i∈Icc 1 sched.g,(2:ℝ)^(2^22:ℕ) ≤ sched.L i := by
    intro i hi
    apply (Real.log_le_log_iff (by positivity) (sched_L_pos sched hs_pos i hi)).1
    rw [Real.log_pow]
    have h := (le_div_iff₀ hlog2).1 (sched.hL_log i hi)
    norm_num [logTwo] at h ⊢
    exact h
  have hn256 : (256:ℝ)≤(n:ℝ) := ((by norm_num : (256:ℝ)≤2^8).trans (two_pow_mono_real (by decide : 8≤1000))).trans hn_1000
  have ht_le_n : t≤(n:ℝ) := ht_le_n0
  have j_eq : prepLevels sched.d sched.g = if sched.g=1 then sched.d 1 else sched.d sched.g+1 := by
    unfold prepLevels
    by_cases h:sched.g=1
    · simp [h]
    · have h' : ¬sched.g≤1:=by have:=sched.hg_ge; omega
      simp [h,h']
  let B:=fun p=>∃ j0 < prepLevels sched.d p,
    isDeficient P (availGates P K_real (sched.w_start p j0) (sched.w_end p j0)) K_real
      (thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p (j0+1)) (j0+1))
  let R:ℝ:=(∑ u∈(range end_pos).filter (fun u=>act u=none),routeOrdinaryLoss valid s₀ act u)/K_real^2
  let trows:=pt.taggedRows (2^15)
  let Rrow:=fun (i:Fin trows.length)=>R_all trows[i.val].prep trows[i.val].level
  have hRnn:0≤R:=div_nonneg (sum_nonneg fun u _=>routeOrdinaryLoss_nonneg valid s₀ act u) (by positivity)
  have hRsum:(∑ i,Rrow i)/K_real^2≤R:=
    div_le_div_of_nonneg_right ((taggedRows_sum_R_le pt (2^15) R_all hR_nn).trans hR_tot_raw) (by positivity)
  have hnear : ∀ p∈Icc 1 sched.g,¬B p→∀ j∈Icc 1 (prepLevels sched.d p),∀ u∈posSets p j,
      2-thetaLevel K_real (sched.L p) (canonWold K_real sched.L sched.d p j) j≤(P.loss ⊤ u:ℝ)/K_real := by
    intro p hp hb j hj u hu
    have hh:=(hdef_dich p hp).resolve_right hb j hj u hu
    apply (le_div_iff₀ hK_pos).2
    linarith only [hh]
  have hmain := same_trace_original_one r_g pt sched.L (n:ℝ) K_real R sched.D B posSets
    (fun u=>(P.loss ⊤ u:ℝ)) sched.hg_ge hn256 hK_ge1 rfl sched.hD_eq
    ((sched.hL_ub 1 (mem_Icc.2 ⟨le_rfl,sched.hg_ge⟩)).trans ht_le_n)
    hLbig sched.hscale sched.hd_eq hdisj_G hP_card_ge
    (fun z hz=>by obtain ⟨p,hp,hz⟩:=mem_biUnion.1 hz; exact ((hG_spec p hp).2.2.2.2.2.2 z hz).1)
    (fun i hi=>⟨(hG_spec i hi).2.2.1,(hG_spec i hi).2.2.2.1⟩)
    (fun i hi=>(hG_spec i hi).2.2.2.2.1)
    Rrow hRnn
    (fun idx=>by
      have hm:=hrow_spec (2^15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
      exact hR_nn _ hm.1 _ (mem_Icc.2 ⟨hm.2.1,hm.2.2.1⟩))
    hRsum
    (fun idx=>by
      have hm:=hrow_spec (2^15) (by norm_num) trows[idx.val] (List.getElem_mem idx.isLt)
      simpa [Rrow,trows] using hm.2.2.2.2.2)
    (fun tr htr=>(hrow_spec (2^15) (by norm_num) tr htr).2.2.2.1)
    (fun tr htr=>(hrow_spec (2^15) (by norm_num) tr htr).2.2.2.2.1)
    (by rw [j_eq]; exact hsmall_g)
    (by rw [j_eq]; exact hself_g)
    (fun p hp j hj=>(hpos_spec p hp j hj).1.le)
    (fun _=>Nat.cast_nonneg _) hnear
  obtain ⟨x_out_g,hx_eq,hx_mem⟩:=hx_out_ex
  exact ⟨act,G,posSets,M_law,r_g,s_pcut,hact_isSome,
    fun a=>⟨x_out_g a,hx_eq a,hs_end_sub_pcut (hx_mem a).1,(hx_mem a).2.1⟩,
    hdisj_G,hP_card_ge,hmain⟩
#print axioms global_original_one_v4
end
end MultiplicationBudget.RollingFourier
