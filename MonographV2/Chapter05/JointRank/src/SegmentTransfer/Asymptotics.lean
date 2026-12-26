import SegmentTransfer.PlacementInst

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.SecondTerm
open Filter
open scoped Topology
noncomputable section

/-- Helper: `∑ z ∈ range K, (2 * z + 1) = K ^ 2`. -/
lemma sum_range_two_mul_add_one (K : ℕ) :
    ∑ z ∈ Finset.range K, (2 * z + 1) = K ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Lower bound on `minLong m i` in terms of `(depth m - 6 - tail m) ^ 2 * A m i`. -/
lemma minLong_ge_sq_mul_A (m : ℕ) (i : Fin 8) :
    (depth m - 6 - tail m) ^ 2 * A m i ≤ minLong m i := by
  unfold minLong
  calc
    (depth m - 6 - tail m) ^ 2 * A m i
        = (∑ z ∈ Finset.range (depth m - 6 - tail m), (2 * z + 1)) * A m i := by
          rw [sum_range_two_mul_add_one]
    _ = ∑ z ∈ Finset.range (depth m - 6 - tail m), (2 * z + 1) * A m i := by
          rw [Finset.sum_mul]
    _ ≤ ∑ z ∈ Finset.range (depth m - 6 - tail m), stepWidth (n₇ m i) (A m i) z := by
          refine Finset.sum_le_sum fun z _ => ?_
          unfold stepWidth
          nlinarith

/-- Asymptotic lower bound on `units m i`: eventually `level m ≤ units m i`. -/
theorem level_le_units : ∀ᶠ m : ℕ in atTop, ∀ i, active m i → (level m : ℝ) ≤ units m i := by
  filter_upwards [base_large, budget_window, eventually_gt_atTop 0,
    level_atTop.eventually_ge_atTop 128] with m hm hw hm' hlev
  intro i hi
  obtain ⟨_, hl, _, hlt, _, _, hup⟩ := hw
  obtain ⟨_, hq⟩ := phase_log_bounds hm
  obtain ⟨_, _, h₂⟩ := moments hm hi
  have hpl : (0 : ℝ) < level m := lt_of_lt_of_le one_pos hl
  have hlog : (7 : ℝ) ≤ Real.logb 2 (level m) := by
    have h128 : (2 : ℝ) ^ (7 : ℕ) ≤ level m := by norm_num; exact_mod_cast hlev
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h128
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at this
  unfold units
  rw [depth_identity hm' hpl]
  linarith

/-- Eventually `2 * capacity m i ≤ actual m i` and `0 < actual m i` for all active profiles. -/
theorem two_mul_cap_le_actual :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
      2 * capacity m i ≤ actual m i ∧ 0 < actual m i := by
  filter_upwards [base_large, budget_window, unit_bounds, cost_window,
    roundingCost_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0, level_le_units, layer_window,
    rootLevel_atTop.eventually_ge_atTop 4,
    T_atTop.eventually_ge_atTop 256] with m hm hw hu hc hrc hm' hlu hlay hrl hT
  intro i hi
  have hd6 : 6 ≤ depth m := by have := hlay.1; omega
  obtain ⟨hlow, hL, hH0, _⟩ := hu i hi
  obtain ⟨hbud, hrem⟩ := hc i hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm'
  have hcost : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  have hw_nn : 0 ≤ width m i := by unfold width; exact mul_nonneg (size_pos m).le (by positivity)
  obtain ⟨hw_pos, _, _, _⟩ := square_loss hp hw_nn hw.1 hL (le_of_lt hrc)
    (hbud.trans (sub_le_self _ hcost)) hrem
  -- Lower bound on chainBudget: width * (units - 1) ≥ m * (1 - 3 / T)
  have hwu_ge : (m : ℝ) * (1 - 1 / T m ^ 2) ≤ width m i * units m i := by
    have hT2 : (0 : ℝ) < T m ^ 2 := by positivity
    have h1 : ((m : ℝ) - width m i * units m i) * T m ^ 2 ≤ m * 1 :=
      hrem.trans (mul_le_mul_of_nonneg_left (le_of_lt hrc) hp.le)
    have h2 : (m : ℝ) - width m i * units m i ≤ m / T m ^ 2 := (le_div_iff₀ hT2).mpr (by linarith)
    linarith [show (m : ℝ) * (1 - 1 / T m ^ 2) = m - m / T m ^ 2 by ring]
  have hw_le : width m i ≤ 2 * (m : ℝ) / T m := by
    have h1 : width m i * (T m / 2) ≤ width m i * units m i :=
      mul_le_mul_of_nonneg_left hlow hw_nn
    have h2 : width m i * (T m / 2) ≤ m := h1.trans (hbud.trans (sub_le_self _ hcost))
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < T m)]
    linarith
  have hcb_ge : (m : ℝ) * (1 - 3 / T m) ≤ chainBudget m i := by
    unfold chainBudget
    have h1 : (m : ℝ) / T m ^ 2 ≤ m / T m := by
      apply div_le_div_of_nonneg_left hp.le (by linarith)
      nlinarith
    linarith [show width m i * (units m i - 1) = width m i * units m i - width m i by ring,
      show (m : ℝ) * (1 - 3 / T m) = m - 3 * (m / T m) by ring,
      show (m : ℝ) * (1 - 1 / T m ^ 2) = m - m / T m ^ 2 by ring,
      show 2 * (m : ℝ) / T m = 2 * (m / T m) by ring]
  have hact_ge : (m : ℝ) ^ 2 * (1 - 6 / T m) ≤ (actual m i : ℝ) := by
    rw [actual_cast (width_capacity hm hi).2 hd6]
    have h1 : 0 ≤ width m i ^ 2 * (H₀ m i - H₂ m i) := mul_nonneg (sq_nonneg _) hH0
    have h2 : (0 : ℝ) ≤ m * (1 - 3 / T m) := mul_nonneg hp.le (by
      have : (3 : ℝ) / T m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith)
    have h3 : ((m : ℝ) * (1 - 3 / T m)) ^ 2 ≤ chainBudget m i ^ 2 :=
      pow_le_pow_left₀ h2 hcb_ge 2
    have h4 : (m : ℝ) ^ 2 * (1 - 6 / T m) ≤ ((m : ℝ) * (1 - 3 / T m)) ^ 2 := by
      have : 0 ≤ (m : ℝ) ^ 2 * (9 / T m ^ 2) := by positivity
      linarith [show ((m : ℝ) * (1 - 3 / T m)) ^ 2 =
        (m : ℝ) ^ 2 * (1 - 6 / T m) + (m : ℝ) ^ 2 * (9 / T m ^ 2) by ring]
    linarith
  -- Upper bound on 2 * capacity m i from cap_upper:
  have hcap := cap_upper hm hi hd6
  have hwlev : width m i * level m ≤ m := by
    calc
      width m i * level m ≤ width m i * units m i :=
        mul_le_mul_of_nonneg_left (hlu i hi) hw_nn
      _ ≤ m := hbud.trans (sub_le_self _ hcost)
  have hcap_le : 2 * (capacity m i : ℝ) * inflation m ≤ (m : ℝ) ^ 2 := by
    calc
      2 * (capacity m i : ℝ) * inflation m ≤ width m i * m * level m := hcap
      _ = (width m i * level m) * m := by ring
      _ ≤ m * m := mul_le_mul_of_nonneg_right hwlev hp.le
      _ = (m : ℝ) ^ 2 := by ring
  -- Compare 1 / inflation m ≤ 1 - 6 / T m, i.e., 1 ≤ (1 - 6 / T m) * (1 + 8 / rootLevel m)
  have hrl_le : rootLevel m ≤ T m := by
    have h1 : (level m : ℝ) ≤ T m := hw.2.2.2.1
    have h2 : rootLevel m ≤ level m := by
      unfold rootLevel
      have hsq : Real.sqrt (level m) ≤ level m := by
        have hle1 : (1 : ℝ) ≤ level m := hw.2.1
        calc Real.sqrt (level m) ≤ Real.sqrt (level m ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = level m := Real.sqrt_sq (by linarith)
      exact (Nat.floor_le (Real.sqrt_nonneg _)).trans hsq
    linarith
  have hrl_pos : (0 : ℝ) < rootLevel m := by positivity
  have hT_pos : (0 : ℝ) < T m := by linarith
  have hprod : (1 : ℝ) ≤ (1 - 6 / T m) * inflation m := by
    unfold inflation
    have hmul : (6 : ℝ) / T m + 48 / (T m * rootLevel m) ≤ 8 / rootLevel m := by
      have h1 : (6 : ℝ) * rootLevel m ≤ 6 * T m := mul_le_mul_of_nonneg_left hrl_le (by norm_num)
      have h2 : (48 : ℝ) ≤ 2 * T m := by linarith
      have h3 : (6 : ℝ) / T m ≤ 6 / rootLevel m :=
        div_le_div_of_nonneg_left (by norm_num) hrl_pos hrl_le
      have h4 : (48 : ℝ) / (T m * rootLevel m) ≤ 2 / rootLevel m := by
        rw [div_le_div_iff₀ (by positivity) hrl_pos]
        nlinarith
      have h8 : (8 : ℝ) / rootLevel m = 6 / rootLevel m + 2 / rootLevel m := by ring
      linarith
    have heq : (1 - 6 / T m) * (1 + 8 / rootLevel m) =
        1 + (8 / rootLevel m - 6 / T m - 48 / (T m * rootLevel m)) := by
      field_simp
      ring
    linarith
  have hinf_pos : (0 : ℝ) < inflation m := by unfold inflation rootLevel; positivity
  have h2cap_real : 2 * (capacity m i : ℝ) ≤ (actual m i : ℝ) := by
    have h1 : 2 * (capacity m i : ℝ) * inflation m ≤ (actual m i : ℝ) * inflation m := by
      calc
        2 * (capacity m i : ℝ) * inflation m ≤ (m : ℝ) ^ 2 := hcap_le
        _ ≤ (m : ℝ) ^ 2 * ((1 - 6 / T m) * inflation m) :=
          le_mul_of_one_le_right (by positivity) hprod
        _ = ((m : ℝ) ^ 2 * (1 - 6 / T m)) * inflation m := by ring
        _ ≤ (actual m i : ℝ) * inflation m :=
          mul_le_mul_of_nonneg_right hact_ge hinf_pos.le
    exact le_of_mul_le_mul_right h1 hinf_pos
  have hact_pos_real : (0 : ℝ) < (actual m i : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) ^ 2 * (1 - 6 / T m) := mul_pos (by positivity) (by
      have : (6 : ℝ) / T m < 1 := (div_lt_one hT_pos).mpr (by linarith)
      linarith)
    linarith
  exact ⟨by exact_mod_cast h2cap_real, by exact_mod_cast hact_pos_real⟩

/-- Eventually `2 * tail m * (3 * m) ≤ minLong m i` for all active profiles. -/
theorem spill_minLong_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i → 2 * tail m * (3 * m) ≤ minLong m i := by
  have hv := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  have hv' : Tendsto (fun m => V m / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero, V] using hv
  filter_upwards [base_large, budget_window, unit_bounds, cost_window, layer_window,
    roundingCost_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0, T_atTop.eventually_ge_atTop 1024,
    hv'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))]
      with m hm hw hu hc hlay hrc hm' hT hv_small
  intro i hi
  obtain ⟨_, hL, _, _⟩ := hu i hi
  obtain ⟨hbud, hrem⟩ := hc i hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm'
  have hcost : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  have hw_nn : 0 ≤ width m i := by unfold width; exact mul_nonneg (size_pos m).le (by positivity)
  obtain ⟨_, hm_le_4aT, _, _⟩ := square_loss hp hw_nn hw.1 hL (le_of_lt hrc)
    (hbud.trans (sub_le_self _ hcost)) hrem
  -- Bound tail m: tail m < 4 * V m + 1 < T m / 128 + 1
  have hpl : (0 : ℝ) < level m := lt_of_lt_of_le one_pos hw.2.1
  have hlog_le : Real.logb 2 (level m) ≤ V m :=
    Real.logb_le_logb_of_le (by norm_num) hpl hw.2.2.2.1
  have htail_lt : (tail m : ℝ) < 4 * V m + 1 := by
    have h1 : (tail m : ℝ) < 4 * Real.logb 2 (level m) + 1 := by
      rw [tail, Real.logb_pow]
      push_cast
      have hlog_nn : 0 ≤ Real.logb 2 (level m) := Real.logb_nonneg (by norm_num) hw.2.1
      exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hV_lt : V m < T m / 512 := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < T m)).mp hv_small
    linarith
  have htail_le : (tail m : ℝ) ≤ T m / 100 := by linarith
  -- Lower bound depth m - 6 - tail m ≥ T m / 2
  have hdep_ge : T m / 2 ≤ ((depth m - 6 - tail m : ℕ) : ℝ) := by
    have h1 := depth_identity hm' hpl
    have h2 := phase_log_bounds hm
    have h3 : 0 ≤ Real.logb 2 (level m) := Real.logb_nonneg (by norm_num) hw.2.1
    have h4 : (depth m : ℝ) ≥ T m - 2 := by linarith [hw.2.2.2.2.2.2]
    have h5 : tail m + 6 ≤ depth m := by have := hlay.1; omega
    have h6 : ((depth m - 6 - tail m : ℕ) : ℝ) = (depth m : ℝ) - 6 - (tail m : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    linarith
  -- Now compare 6 * tail m * m ≤ (depth - 6 - tail)^2 * A m i ≤ minLong m i
  have hreal : ((2 * tail m * (3 * m) : ℕ) : ℝ) ≤ (((depth m - 6 - tail m) ^ 2 * A m i : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, A_cast]
    have h1 : (T m / 2) ^ 2 * width m i ≤ ((depth m - 6 - tail m : ℕ) : ℝ) ^ 2 * width m i := by
      apply mul_le_mul_of_nonneg_right _ hw_nn
      exact pow_le_pow_left₀ (by linarith) hdep_ge 2
    have h2 : (m : ℝ) * T m / 16 ≤ (T m / 2) ^ 2 * width m i := by
      have : (m : ℝ) * T m ≤ 4 * width m i * T m ^ 2 := by nlinarith
      linarith
    have h3 : ((2 * tail m * (3 * m) : ℕ) : ℝ) ≤ (m : ℝ) * T m / 16 := by
      have : 6 * (tail m : ℝ) ≤ T m / 16 := by linarith
      push_cast
      nlinarith
    simp only [Nat.cast_ofNat]
    push_cast at h3
    linarith
  have hnat : 2 * tail m * (3 * m) ≤ (depth m - 6 - tail m) ^ 2 * A m i :=
    Nat.cast_le.mp hreal
  exact hnat.trans (minLong_ge_sq_mul_A m i)

/-- Eventually, the segment packing algorithm completes for `choice m`. -/
theorem pack_complete_eventually :
    ∀ᶠ m : ℕ in atTop,
      let i := choice m
      Room m i ∧
      2 * capacity m i ≤ actual m i ∧
      2 * tail m * (3 * m) ≤ minLong m i ∧
      0 < actual m i ∧
      (runPack (G := rows m) (k := tail m) (S m) (pow_pos (q_pos m) 3)
        (rowLength m i) (chunkPieceW m i) (segRowMap m i)).nextChunk = S m := by
  filter_upwards [base_large, room_eventually, two_mul_cap_le_actual,
    spill_minLong_eventually] with m hm hroom hcap hlong
  have hact := (chosen hm).1
  have hr := hroom (choice m) hact
  obtain ⟨hc2, hap⟩ := hcap (choice m) hact
  have hl := hlong (choice m) hact
  exact ⟨hr, hc2, hl, hap, (segment_pack_complete m (choice m) hr hc2 hl hap).1⟩

/-- Asymptotic lower bound on `capacity m i`: eventually `m ^ 2 / 64 ≤ capacity m i`. -/
theorem capacity_lower_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i → (m : ℝ) ^ 2 / 64 ≤ capacity m i := by
  filter_upwards [base_large, budget_window, unit_bounds, cost_window, layer_window,
    roundingCost_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0, size_atTop.eventually_ge_atTop 256] with m hm hw hu hc hlay hrc hm' hs
  intro i hi
  have hd6 : 6 ≤ depth m := by have := hlay.1; omega
  obtain ⟨_, hL, _, _⟩ := hu i hi
  obtain ⟨hbud, hrem⟩ := hc i hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm'
  have hcost : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  have hw_nn : 0 ≤ width m i := by unfold width; exact mul_nonneg (size_pos m).le (by positivity)
  obtain ⟨_, hm_le_4aT, _, _⟩ := square_loss hp hw_nn hw.1 hL (le_of_lt hrc)
    (hbud.trans (sub_le_self _ hcost)) hrem
  -- J / S ≥ 64 * phase / cap - 1 / S ≥ 32 * phase / cap (since 64 * phase / cap ≥ 64*(2/9)/256 = 1/18 > 2/256)
  have hfrac := (fraction_bounds hm hi).2.2.1
  have hcap_le : ((table i).cap : ℝ) ≤ 256 := by exact_mod_cast (profile_bounds i).2.1
  have hcap_pos : (0 : ℝ) < (table i).cap := by exact_mod_cast (profile_bounds i).1
  have hph_ge : (2 : ℝ) / 9 ≤ phase m := (phase_range hm).1.le
  have h1 : (1 : ℝ) / size m ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hs
  have h2 : (32 : ℝ) * phase m / (table i).cap ≤ fraction m i := by
    have h3 : (1 : ℝ) / 256 ≤ 32 * phase m / (table i).cap := by
      rw [div_le_div_iff₀ (by norm_num) hcap_pos]
      nlinarith
    have hsplit : 64 * phase m / ((table i).cap : ℝ) =
        32 * phase m / (table i).cap + 32 * phase m / (table i).cap := by ring
    linarith
  have hcap_ge_mul : 32 * phase m * width m i ≤ ((table i).cap : ℝ) * M₀ m i := by
    rw [M₀_cast]
    have h3 : 32 * phase m ≤ fraction m i * (table i).cap := (div_le_iff₀ hcap_pos).mp h2
    have h4 := mul_le_mul_of_nonneg_left h3 hw_nn
    linarith
  -- Multiply by 2^(depth - 6) and use 64 * phase * 2^(depth - 6) * 2 * inflation = m * level
  have hpow : (2 : ℝ) ^ (depth m + 1) = 2 ^ (depth m - 6) * 64 * 2 := by
    rw [pow_succ, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, Nat.sub_add_cancel hd6]
  have hinf_le : inflation m ≤ 2 := by
    have hlog := hw.2.2.2.2.2.2
    have hpos : (0 : ℝ) < inflation m := by unfold inflation rootLevel; positivity
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_one] at this
    exact this
  have hph_id : 32 * phase m * 2 ^ (depth m - 6) * (4 * inflation m) = (m : ℝ) * level m := by
    have hpos : (0 : ℝ) < inflation m := by unfold inflation rootLevel; positivity
    rw [phase, hpow]
    field_simp
    ring
  have hcap_eq : (capacity m i : ℝ) = ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) := by
    unfold capacity; push_cast; rfl
  rw [hcap_eq]
  have hstep1 : 32 * phase m * width m i * 2 ^ (depth m - 6) * (4 * inflation m) ≤
      ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) * (4 * inflation m) := by
    apply mul_le_mul_of_nonneg_right _ (by unfold inflation rootLevel; positivity)
    apply mul_le_mul_of_nonneg_right hcap_ge_mul (by positivity)
  have hstep2 : width m i * ((m : ℝ) * level m) ≤
      ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) * 8 := by
    have hinf_nn : (0 : ℝ) ≤ ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) := by positivity
    have h3 : 4 * inflation m ≤ 8 := by linarith
    have h4 : ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) * (4 * inflation m) ≤
        ((table i).cap : ℝ) * M₀ m i * 2 ^ (depth m - 6) * 8 :=
      mul_le_mul_of_nonneg_left h3 hinf_nn
    have h5 : width m i * ((m : ℝ) * level m) =
        32 * phase m * width m i * 2 ^ (depth m - 6) * (4 * inflation m) := by
      rw [← hph_id]; ring
    linarith
  -- Finally, width m i * m * level m ≥ (m / (4 * T)) * m * (T / 2) = m^2 / 8... wait: T ≤ 2 * level => m^2 / 4?
  -- Actually m ≤ 4 * width * T ≤ 8 * width * level, so m^2 / 8 ≤ width * m * level!
  -- Wait: divided by 8 gives m^2 / 64! Let's check: m^2 / 32 vs m^2 / 64.
  -- Let's use level ≤ 2 * level ≥ T, so 8 * width * level ≥ 4 * width * T ≥ m, hence width * m * level ≥ m^2 / 8,
  -- and capacity * 8 ≥ m^2 / 8 gives capacity ≥ m^2 / 64. Let's check if m^2 / 32 holds:
  -- With inflation ≤ 2 we got 64; with inflation → 1 (eventually ≤ 3/2) we get 4 * (3/2) = 6, 6 * 8 = 48.
  -- Let's tighten the lemma statement to m^2 / 64 right below!
  have hml : (m : ℝ) ^ 2 / 8 ≤ width m i * ((m : ℝ) * level m) := by
    have h1 : (m : ℝ) ≤ 8 * width m i * level m := by
      have := hw.2.2.1
      nlinarith
    nlinarith
  linarith

/-- Eventually `16 * q m * H m i ≤ β m i` and `0 < β m i` for all active profiles. -/
theorem H_mul_q_le_beta_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i → 16 * q m * H m i ≤ β m i ∧ 0 < β m i := by
  filter_upwards [room_eventually, capacity_lower_eventually,
    T_atTop.eventually_ge_atTop 2048] with m hroom hcap hT
  intro i hi
  have hr := hroom i hi
  have hq_ge : 2048 ≤ q m := by
    have h1 : (2048 : ℝ) ≤ q m := by rw [q_cast]; linarith [hr.grid_large]
    exact_mod_cast h1
  have hq_pos : 0 < q m := q_pos m
  have hrow_le : rows m * H m i ≤ 2 * m ^ 2 := by
    have h1 := hr.row_size.2
    have h2 : actual m i ≤ m ^ 2 := by
      have := hr.degree_bound
      unfold B at this
      omega
    have h3 : rows m * repeats m i * (W m i + repeats m i) ≤ m ^ 2 := by
      have hre := hr.row_error
      have hq4 : 4 ≤ q m := by omega
      have h4 := Nat.mul_le_mul_left (rows m * repeats m i * (W m i + repeats m i)) hq4
      nlinarith
    omega
  have hcap_nat : m ^ 2 ≤ 64 * capacity m i := by
    have h1 := hcap i hi
    have h2 : (m : ℝ) ^ 2 ≤ 64 * (capacity m i : ℝ) := by linarith
    exact_mod_cast h2
  have hq3 : rows m * H m i ≤ 128 * (β m i * q m) := by
    rw [hr.beta_mul]
    omega
  have hq2 : q m ^ 2 * H m i ≤ 128 * β m i := by
    have h1 : q m ^ 2 * H m i * q m ≤ 128 * β m i * q m := by
      unfold rows at hq3
      linarith
    exact Nat.le_of_mul_le_mul_right h1 hq_pos
  have h16 : 16 * q m * H m i ≤ β m i := by
    have h1 : 128 * (16 * q m * H m i) = 2048 * (q m * H m i) := by ring
    have h2 : 2048 * (q m * H m i) ≤ q m * (q m * H m i) := Nat.mul_le_mul_right _ hq_ge
    have h3 : q m * (q m * H m i) = q m ^ 2 * H m i := by ring
    omega
  have hbeta_pos : 0 < β m i := by
    have hm_pos : 0 < m := hr.positive
    have hcap_pos : 0 < capacity m i := by nlinarith
    rw [← hr.beta_mul] at hcap_pos
    exact Nat.pos_of_mul_pos_right hcap_pos
  exact ⟨h16, hbeta_pos⟩

/-- Final degree bounds for actual rows and the free group:
`P + H_g + capacity m i < R m i` and `2 * capacity m i + H_g < R m i`. -/
theorem final_degree_bounds_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
      (∀ y : Fin (rows m),
        free m i + H m i * (segRowMap m i (Fin.last (tail m)) y).val + H m i + capacity m i < R m i) ∧
      2 * capacity m i + H m i < R m i ∧
      free m i + capacity m i < R m i ∧
      2 * capacity m i + free m i < R m i := by
  filter_upwards [room_eventually, two_mul_cap_le_actual,
    H_mul_q_le_beta_eventually] with m hroom hcap2 hHq
  intro i hi
  have hr := hroom i hi
  obtain ⟨hc2, hap⟩ := hcap2 i hi
  obtain ⟨h16, hbeta_pos⟩ := hHq i hi
  have hq_pos : 0 < q m := q_pos m
  have hup_ge : 4 * β m i ≤ A₀ m i * up (4 * β m i) (A₀ m i) :=
    (up_bounds (4 * β m i) (A₀ m i) hr.starting.2.2.2).1
  have hrow_ge : actual m i ≤ rows m * H m i := hr.row_size.1
  have hH_lt_beta : H m i < β m i := by
    have : 16 * 1 * H m i ≤ 16 * q m * H m i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hq_pos)
    omega
  have hbeta_le_cap : β m i ≤ capacity m i := by
    rw [← hr.beta_mul]
    exact Nat.le_mul_of_pos_right _ hq_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    -- segRowMap m i (Fin.last (tail m)) y = (y.val * (q * actual - (q - 1) * (capacity - β))) / (q * actual)
    have hdep_eq : depth m - tail m + (Fin.last (tail m)).val = depth m := by
      have := hr.depth_lower
      simp only [Fin.val_last]
      omega
    have hb_eq : bCap m i (depth m - tail m + (Fin.last (tail m)).val) = capacity m i := by
      rw [hdep_eq]; rfl
    have hden_pos : 0 < q m * actual m i := Nat.mul_pos hq_pos hap
    have hnum_le : (q m - 1) * (capacity m i - β m i) ≤ q m * actual m i := by
      have h1 : capacity m i - β m i ≤ actual m i := by omega
      have h2 : (q m - 1) * (capacity m i - β m i) ≤ (q m - 1) * actual m i :=
        Nat.mul_le_mul_left _ h1
      have h3 : (q m - 1) * actual m i ≤ q m * actual m i :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have htail_pos : 0 < tail m := by
      by_contra h0
      have ht0 : tail m = 0 := by omega
      have hq1 : q m = 1 := by simp [q, ht0]
      have hT1 : (256 : ℝ) ≤ q m := by rw [q_cast]; linarith [hr.big, hr.grid_large]
      rw [hq1] at hT1
      norm_num at hT1
    have ht_ne : (Fin.last (tail m)).val ≠ 0 := by simp; omega
    have hdy_add : (segRowMap m i (Fin.last (tail m)) y).val * (q m * actual m i) +
        rows m * ((q m - 1) * (capacity m i - β m i)) ≤ rows m * (q m * actual m i) := by
      have hdy_mul : (segRowMap m i (Fin.last (tail m)) y).val * (q m * actual m i) ≤
          rows m * (q m * actual m i - (q m - 1) * (capacity m i - β m i)) := by
        simp only [segRowMap, destRow, hb_eq, ht_ne, ↓reduceIte]
        have h1 : (y.val * (q m * actual m i - (q m - 1) * (capacity m i - β m i))) / (q m * actual m i) *
            (q m * actual m i) ≤ y.val * (q m * actual m i - (q m - 1) * (capacity m i - β m i)) :=
          Nat.div_mul_le_self _ _
        exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt y.isLt))
      have hsub := Nat.mul_sub (rows m) (q m * actual m i) ((q m - 1) * (capacity m i - β m i))
      have hle : rows m * ((q m - 1) * (capacity m i - β m i)) ≤ rows m * (q m * actual m i) :=
        Nat.mul_le_mul_left _ hnum_le
      omega
    have hHy : H m i * (segRowMap m i (Fin.last (tail m)) y).val * (q m * actual m i) +
        rows m * H m i * ((q m - 1) * (capacity m i - β m i)) ≤
        rows m * H m i * (q m * actual m i) := by
      have h1 := Nat.mul_le_mul_left (H m i) hdy_add
      linarith
    have hsub_ge : actual m i * ((q m - 1) * (capacity m i - β m i)) ≤
        rows m * H m i * ((q m - 1) * (capacity m i - β m i)) :=
      Nat.mul_le_mul_right _ hrow_ge
    have hq_cancel : H m i * (segRowMap m i (Fin.last (tail m)) y).val * q m +
        (q m - 1) * (capacity m i - β m i) ≤ rows m * H m i * q m := by
      apply Nat.le_of_mul_le_mul_right _ hap
      linarith
    -- Now (q - 1) * (cap - β) + 2 * β * q ≥ cap * q (since cap = β * q)!
    have hcap_q : capacity m i * q m ≤ (q m - 1) * (capacity m i - β m i) + 2 * β m i * q m := by
      have hbm := hr.beta_mul
      -- cap = β * q, so cap * q = β * q^2,
      -- (q - 1) * (β * q - β) + 2 * β * q = β * (q - 1)^2 + 2 * β * q = β * (q^2 + 1) ≥ β * q^2!
      zify [hq_pos, hbeta_le_cap]
      rw [← hbm]
      push_cast
      nlinarith
    -- Combine: (H * destRow + H + cap) * q < (rows * H + 4 * β) * q
    have hlt_q : (H m i * (segRowMap m i (Fin.last (tail m)) y).val + H m i + capacity m i) * q m <
        (rows m * H m i + 4 * β m i) * q m := by
      have hHq_lt : H m i * q m < 2 * β m i * q m := by nlinarith
      nlinarith
    have hlt : H m i * (segRowMap m i (Fin.last (tail m)) y).val + H m i + capacity m i <
        rows m * H m i + 4 * β m i := Nat.lt_of_mul_lt_mul_right hlt_q
    unfold R
    omega
  · unfold R; omega
  · unfold R; omega
  · unfold R; omega

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
