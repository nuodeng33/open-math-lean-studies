module
public import RollingFourier.PrepBlock
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter ActivationBudget CutRanks Variations Specialization LocalFlags
open scoped NNReal
noncomputable section
/-- Target available-gate count in candidate window `(p, j)`: `⌊L_p * K / (100 * j^2)⌋₊`. -/
def windowCount100 (K_real : ℝ) (L : ℕ → ℝ) (p j : ℕ) : ℕ :=
  ⌊L p * K_real / (100 * (j : ℝ) ^ 2)⌋₊

/-- List of alternating `[W_size(p, 1), D, W_size(p, 2), D, ...]` for preparation `p`. -/
def sliceSizes100 (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) : List ℕ :=
  ((List.range (prepLevels d p)).map (fun j0 => [windowCount100 K_real L p (j0 + 1), D])).flatten

lemma sliceSizes100_length (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) :
    (sliceSizes100 K_real L d D p).length = 2 * prepLevels d p := by
  unfold sliceSizes100
  induction (prepLevels d p) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp; omega

lemma sliceSizes100_sum (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) :
    (sliceSizes100 K_real L d D p).sum =
      ∑ j0 ∈ range (prepLevels d p), (windowCount100 K_real L p (j0 + 1) + D) := by
  unfold sliceSizes100
  induction (prepLevels d p) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ih, sum_range_succ]
    simp

private lemma pairList_length (f : ℕ → ℕ) (D m : ℕ) :
    (((List.range m).map (fun k => [f k, D])).flatten).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp; omega

private lemma pairList_get_even (f : ℕ → ℕ) (D m j0 : ℕ) (hj0 : j0 < m)
    (hidx : 2 * j0 < (((List.range m).map (fun k => [f k, D])).flatten).length) :
    (((List.range m).map (fun k => [f k, D])).flatten)[2 * j0]'hidx = f j0 := by
  induction m generalizing j0 with
  | zero => omega
  | succ m ih =>
    have hlen := pairList_length f D m
    simp only [List.range_succ, List.map_append, List.flatten_append]
    by_cases hlt : j0 < m
    · rw [List.getElem_append_left (by omega)]
      exact ih j0 hlt (by omega)
    · have heq : j0 = m := by omega
      subst heq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma pairList_get_odd (f : ℕ → ℕ) (D m j0 : ℕ) (hj0 : j0 < m)
    (hidx : 2 * j0 + 1 < (((List.range m).map (fun k => [f k, D])).flatten).length) :
    (((List.range m).map (fun k => [f k, D])).flatten)[2 * j0 + 1]'hidx = D := by
  induction m generalizing j0 with
  | zero => omega
  | succ m ih =>
    have hlen := pairList_length f D m
    simp only [List.range_succ, List.map_append, List.flatten_append]
    by_cases hlt : j0 < m
    · rw [List.getElem_append_left (by omega)]
      exact ih j0 hlt (by omega)
    · have heq : j0 = m := by omega
      subst heq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

lemma sliceSizes100_get_even (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p j0 : ℕ)
    (hj0 : j0 < prepLevels d p)
    (hidx : 2 * j0 < (sliceSizes100 K_real L d D p).length) :
    (sliceSizes100 K_real L d D p)[2 * j0]'hidx = windowCount100 K_real L p (j0 + 1) :=
  pairList_get_even (fun k => windowCount100 K_real L p (k + 1)) D (prepLevels d p) j0 hj0 hidx

lemma sliceSizes100_get_odd (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p j0 : ℕ)
    (hj0 : j0 < prepLevels d p)
    (hidx : 2 * j0 + 1 < (sliceSizes100 K_real L d D p).length) :
    (sliceSizes100 K_real L d D p)[2 * j0 + 1]'hidx = D :=
  pairList_get_odd (fun k => windowCount100 K_real L p (k + 1)) D (prepLevels d p) j0 hj0 hidx


/-- Local preparation schedule: no N_block, hN1_half, source-set partition,
global cutoff cost, or residual SECOND-TERM budget. -/
structure OriginalPrepSchedule {K : Type} [Field K] [CharZero K] (P : Route K) (n p_cut : ℕ) (s : ℝ) where
  D : ℕ
  g : ℕ
  L : ℕ → ℝ
  d : ℕ → ℕ
  b_start : ℕ → ℕ
  b_end : ℕ → ℕ
  w_start : ℕ → ℕ → ℕ
  w_end : ℕ → ℕ → ℕ
  warm_end : ℕ → ℕ → ℕ
  hD_eq : D = ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1
  hg_ge : 1 ≤ g
  hd_eq : ∀ p ∈ Icc 1 g, d p = canonD (L p)
  hL_log : ∀ p ∈ Icc 1 g, (2 : ℝ) ^ (22 : ℕ) ≤ logTwo (L p)
  hL_ub : ∀ p ∈ Icc 1 g, L p ≤ logTwo (n : ℝ)
  hL_g_lb : s / 128 ≤ L g
  hscale : ∀ p, 1 ≤ p → p < g → (3 / 2 : ℝ) * L (p + 1) ≤ L p
  hb_range : ∀ p ∈ Icc 1 (g + 1), 0 ≤ b_start p ∧ b_start p < b_end p ∧ b_end p ≤ p_cut
  hw_range : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    b_start (p + 1) ≤ w_start p j0 ∧ w_start p j0 < w_end p j0 ∧
    w_end p j0 < warm_end p j0 ∧ warm_end p j0 ≤ b_end (p + 1)
  hw_mono : ∀ p ∈ Icc 1 g, ∀ j0, j0 + 1 < prepLevels d p → warm_end p j0 ≤ w_start p (j0 + 1)
  hw_card : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    (availGates P ((n : ℝ) / logTwo (n : ℝ)) (w_start p j0) (w_end p j0)).card =
      windowCount100 ((n : ℝ) / logTwo (n : ℝ)) L p (j0 + 1)
  hwarm_card : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    D ≤ (availGates P ((n : ℝ) / logTwo (n : ℝ)) (w_end p j0) (warm_end p j0)).card

private lemma orig_mem_availGates_iff {K : Type} [Field K] [CharZero K] (P : Route K) (K_real : ℝ) (a b x : ℕ) :
    x ∈ availGates P K_real a b ↔ (a ≤ x ∧ x < b) ∧ (P.loss ⊤ x : ℝ) ≤ 128 * K_real := by
  unfold availGates; rw [Finset.mem_filter, Finset.mem_Ico]

/-- An actual window schedule inside arbitrary given preparation intervals,
using only their original LK/4 available-gate capacity. -/
theorem original_prep_schedule_exists {K : Type} [Field K] [CharZero K]
    (P : Route K) (n p_cut g : ℕ) (s : ℝ) (L : ℕ→ℝ)
    (b_start b_end:ℕ→ℕ)
    (hn : N₀_sched ≤ (n : ℝ))
    (hg_ge:1≤g)
    (hL_pos:∀ p∈Icc 1 g,0<L p)
    (hL_log:∀ p∈Icc 1 g,(2:ℝ)^22≤logTwo (L p))
    (hL_ub:∀ p∈Icc 1 g,L p≤logTwo (n:ℝ))
    (hL_g_lb:s/128≤L g)
    (hscale:∀ p,1≤p→p<g→(3/2:ℝ)*L (p+1)≤L p)
    (hb_range:∀ p∈Icc 1 (g+1),0≤b_start p ∧ b_start p<b_end p ∧ b_end p≤p_cut)
    (hcapacity:∀ p∈Icc 1 g,
      L p*((n:ℝ)/logTwo n)/4≤((availGates P ((n:ℝ)/logTwo n) (b_start (p+1)) (b_end (p+1))).card:ℝ)) :
    ∃ sched : OriginalPrepSchedule P n p_cut s,
       sched.g=g ∧ sched.L=L ∧ sched.b_start=b_start ∧ sched.b_end=b_end := by
  classical
  let t:=logTwo (n:ℝ)
  let K_real:=(n:ℝ)/t
  let D:ℕ:=⌈128*K_real⌉₊+1
  let d:=fun p=>canonD (L p)
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hl1:=log2_bounds.1
  have hK_ge1:1≤K_real:=K_real_ge_one_of_N0 hn
  have hK_pos:0<K_real:=by linarith
  have hD_le:(D:ℝ)≤128*K_real+2:=by
    dsimp [D]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤128*K_real)]
  -- Inside each block p + 1 (p ∈ Icc 1 g), slice into 2 * prepLevels d p sub-windows
  have hsub_slice : ∀ p ∈ Icc 1 g,
      ∃ (wcuts : List (ℕ × ℕ)) (hwlen : wcuts.length = 2 * prepLevels d p),
        (∀ i (hi : i < wcuts.length),
          b_start (p + 1) ≤ (wcuts[i]).1 ∧ (wcuts[i]).1 < (wcuts[i]).2 ∧ (wcuts[i]).2 ≤ b_end (p + 1)) ∧
        (∀ i (hi : i + 1 < wcuts.length), (wcuts[i]).2 ≤ (wcuts[i + 1]).1) ∧
        (∀ i (hi : i < wcuts.length),
          (availGates P K_real (b_start (p + 1)) (b_end (p + 1)) |>.filter
            (fun x => (wcuts[i]).1 ≤ x ∧ x < (wcuts[i]).2)).card =
            (sliceSizes100 K_real L d D p)[i]'(by rw [sliceSizes100_length]; omega)) := by
    intro p hp
    have ⟨hp1, hpg⟩ := mem_Icc.1 hp
    have hLp_log := hL_log p hp
    have hLp_pos : 0 < L p := hL_pos p hp
    have hLp_eq : L p = (2 : ℝ) ^ (logTwo (L p)) := by
      unfold logTwo
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2.ne', Real.exp_log hLp_pos]
    have hLp_100 : (2 : ℝ) ^ (100 : ℕ) ≤ L p := by
      rw [hLp_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by norm_num) hLp_log)
    have ⟨_, _, _, hdp_log⟩ := canonD_specs (L p) hLp_100
    change (canonD (L p) : ℝ) ≤ 3 * logTwo (L p) at hdp_log
    have hlevels_ub : (prepLevels d p : ℝ) ≤ 3 * logTwo (L p) + 1 := by
      unfold prepLevels
      dsimp only [d]
      split_ifs
      · linarith only [hdp_log]
      · push_cast; linarith only [hdp_log]
    have hpos_sz : ∀ m ∈ sliceSizes100 K_real L d D p, 0 < m := by
      intro m hm
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
      rw [sliceSizes100_length] at hidx
      rcases Nat.even_or_odd' idx with ⟨j0, rfl | rfl⟩
      · rw [sliceSizes100_get_even K_real L d D p j0 (by omega) (by rw [sliceSizes100_length]; omega)]
        unfold windowCount100
        apply Nat.floor_pos.2
        rw [one_le_div (by positivity)]
        have hj_le : ((j0 + 1 : ℕ) : ℝ) ≤ 4 * logTwo (L p) := by
          have h1 : ((j0 + 1 : ℕ) : ℝ) ≤ (prepLevels d p : ℝ) := by exact_mod_cast (by omega : j0 + 1 ≤ prepLevels d p)
          linarith only [h1, hlevels_ub, hLp_log]
        have hlog_le : logTwo (L p) ≤ 16 * (L p) ^ (1 / 8 : ℝ) := by
          have h := logTwo_le_rpow (L p) (1 / 8) hLp_pos (by norm_num)
          have h2 : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * Real.log 2 := by linarith only [hl1]
          refine h.trans ?_
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [h2, Real.rpow_pos_of_pos hLp_pos (1 / 8 : ℝ)]
        have hj2 : ((j0 + 1 : ℕ) : ℝ) ^ 2 ≤ (64 * (L p) ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hj_le, hlog_le]) 2
        have h64 : (64 * (L p) ^ (1 / 8 : ℝ)) ^ 2 = 4096 * (L p) ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((L p) ^ (1 / 8 : ℝ)), ← Real.rpow_mul hLp_pos.le]
          norm_num
        have hmul : L p = (L p) ^ (1 / 4 : ℝ) * (L p) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hLp_pos]; norm_num
        have hL34 : (100 * 4096 : ℝ) ≤ (L p) ^ (3 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
          refine le_trans ?_ h
          have : (100 * 4096 : ℝ) ≤ (2 : ℝ) ^ (19 : ℝ) := by norm_num
          refine this.trans ?_
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hpos14 : 0 ≤ (L p) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLp_pos.le _
        have hstep : 100 * ((j0 + 1 : ℕ) : ℝ) ^ 2 ≤ L p := by
          calc 100 * ((j0 + 1 : ℕ) : ℝ) ^ 2
              ≤ 100 * (4096 * (L p) ^ (1 / 4 : ℝ)) := by nlinarith only [hj2, h64]
            _ = (100 * 4096 : ℝ) * (L p) ^ (1 / 4 : ℝ) := by ring
            _ ≤ (L p) ^ (3 / 4 : ℝ) * (L p) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hL34 hpos14
            _ = (L p) ^ (1 / 4 : ℝ) * (L p) ^ (3 / 4 : ℝ) := by ring
            _ = L p := hmul.symm
        nlinarith only [hstep, hLp_pos, hK_ge1]
      · rw [sliceSizes100_get_odd K_real L d D p j0 (by omega) (by rw [sliceSizes100_length]; omega)]
        dsimp only [D]; omega
    have hsum_sz : (sliceSizes100 K_real L d D p).sum ≤
        (availGates P K_real (b_start (p + 1)) (b_end (p + 1))).card := by
      -- Sum ≤ L_p * K / 50 + (3 * logTwo L_p + 1) * (128 * K + 2) ≤ L_p * K / 8 ≤ block (p+1) card
      have hcard_next := hcapacity p hp
      have hR : ((sliceSizes100 K_real L d D p).sum : ℝ) ≤ L p * K_real / 4 := by
        rw [sliceSizes100_sum, Nat.cast_sum]
        have h1 : (∑ j0 ∈ range (prepLevels d p), ((windowCount100 K_real L p (j0 + 1) + D : ℕ) : ℝ)) ≤
            (∑ j0 ∈ range (prepLevels d p), (L p * K_real / (100 * ((j0 + 1 : ℕ) : ℝ) ^ 2) + (D : ℝ))) := by
          apply sum_le_sum
          intro j0 _
          rw [Nat.cast_add]
          unfold windowCount100
          have hnn : (0 : ℝ) ≤ L p * K_real / (100 * ((j0 + 1 : ℕ) : ℝ) ^ 2) := by positivity
          linarith only [Nat.floor_le hnn]
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h1
        have hsum_w : (∑ j0 ∈ range (prepLevels d p), L p * K_real / (100 * ((j0 + 1 : ℕ) : ℝ) ^ 2)) ≤
            L p * K_real / 50 := by
          have hfac : ∀ j0, L p * K_real / (100 * ((j0 + 1 : ℕ) : ℝ) ^ 2) =
              (L p * K_real / 100) * (1 / ((j0 + 1 : ℕ) : ℝ) ^ 2) := fun j0 => by ring
          simp_rw [hfac, ← mul_sum]
          have h2 := sum_inv_sq_le_two (prepLevels d p)
          have hpos : 0 ≤ L p * K_real / 100 := by positivity
          nlinarith only [h2, hpos]
        have hD_term : (prepLevels d p : ℝ) * (D : ℝ) ≤ L p * K_real / 8 := by
          have hD130 : (D : ℝ) ≤ 130 * K_real := by linarith only [hD_le, hK_ge1]
          have hlev4 : (prepLevels d p : ℝ) ≤ 4 * logTwo (L p) := by linarith only [hlevels_ub, hLp_log]
          have hlog_le : logTwo (L p) ≤ 16 * (L p) ^ (1 / 8 : ℝ) := by
            have h := logTwo_le_rpow (L p) (1 / 8) hLp_pos (by norm_num)
            have h2 : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * Real.log 2 := by linarith only [hl1]
            refine h.trans ?_
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [h2, Real.rpow_pos_of_pos hLp_pos (1 / 8 : ℝ)]
          have hmul : L p = (L p) ^ (1 / 8 : ℝ) * (L p) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hLp_pos]; norm_num
          have hL78 : (8 * 4 * 16 * 130 : ℝ) ≤ (L p) ^ (7 / 8 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 7 / 8)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
            refine le_trans ?_ h
            have : (8 * 4 * 16 * 130 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
            exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          have hpos18 : 0 ≤ (L p) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hLp_pos.le _
          have hstep1 : (prepLevels d p : ℝ) * (D : ℝ) ≤ (4 * (16 * (L p) ^ (1 / 8 : ℝ))) * (130 * K_real) :=
            mul_le_mul (hlev4.trans (by linarith only [hlog_le])) hD130 (Nat.cast_nonneg _) (by positivity)
          refine hstep1.trans ?_
          have hstep2 : (4 * 16 * 130 : ℝ) * (L p) ^ (1 / 8 : ℝ) ≤ L p / 8 := by
            rw [le_div_iff₀ (by norm_num)]
            calc (4 * 16 * 130 : ℝ) * (L p) ^ (1 / 8 : ℝ) * 8
                = (8 * 4 * 16 * 130 : ℝ) * (L p) ^ (1 / 8 : ℝ) := by ring
              _ ≤ (L p) ^ (7 / 8 : ℝ) * (L p) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hL78 hpos18
              _ = (L p) ^ (1 / 8 : ℝ) * (L p) ^ (7 / 8 : ℝ) := by ring
              _ = L p := hmul.symm
          have hrew : (4 * (16 * (L p) ^ (1 / 8 : ℝ))) * (130 * K_real) =
              ((4 * 16 * 130 : ℝ) * (L p) ^ (1 / 8 : ℝ)) * K_real := by ring
          rw [hrew]
          have : L p * K_real / 8 = (L p / 8) * K_real := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hstep2 hK_pos.le
        have hLK_nn : 0 ≤ L p * K_real := by positivity
        linarith only [h1, hsum_w, hD_term, hLK_nn]
      exact_mod_cast hR.trans hcard_next
    obtain ⟨wcuts, hwlen, hwrg, hwmo, hwcd⟩ :=
      sliceInterval (availGates P K_real (b_start (p + 1)) (b_end (p + 1)))
        (b_start (p + 1)) (b_end (p + 1)) (filter_subset _ _)
        (sliceSizes100 K_real L d D p) hpos_sz hsum_sz
    refine ⟨wcuts, by rw [hwlen, sliceSizes100_length], hwrg, hwmo, fun i hi => ?_⟩
    exact hwcd i hi
  -- Extract w_start, w_end, warm_end via Classical.choose
  let wcuts_fn : ∀ p, ℕ → (ℕ × ℕ) := fun p i =>
    if hp : p ∈ Icc 1 g then
      let h := hsub_slice p hp
      let wc := Classical.choose h
      if hi : i < wc.length then wc[i]'hi else (b_start (p + 1), b_end (p + 1))
    else (D, p_cut)
  let w_start : ℕ → ℕ → ℕ := fun p j0 => (wcuts_fn p (2 * j0)).1
  let w_end : ℕ → ℕ → ℕ := fun p j0 => (wcuts_fn p (2 * j0)).2
  let warm_end : ℕ → ℕ → ℕ := fun p j0 => (wcuts_fn p (2 * j0 + 1)).2
  refine ⟨⟨D,g,L,d,b_start,b_end,w_start,w_end,warm_end,rfl,hg_ge,
    fun _ _=>rfl,hL_log,hL_ub,hL_g_lb,hscale,hb_range,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro p hp j0 hj0
    have hspec := Classical.choose_spec (hsub_slice p hp)
    obtain ⟨hwlen, hwrg, hwmo, _⟩ := hspec
    have hi0 : 2 * j0 < (Classical.choose (hsub_slice p hp)).length := by omega
    have hi1 : 2 * j0 + 1 < (Classical.choose (hsub_slice p hp)).length := by omega
    have h0 := hwrg (2 * j0) hi0
    have h1 := hwrg (2 * j0 + 1) hi1
    have hmo := hwmo (2 * j0) (by omega)
    dsimp only [w_start, w_end, warm_end, wcuts_fn]
    simp only [hp, ↓reduceDIte, hi0, hi1]
    exact ⟨h0.1, h0.2.1, lt_of_le_of_lt hmo h1.2.1, h1.2.2⟩
  · intro p hp j0 hj0
    have hspec := Classical.choose_spec (hsub_slice p hp)
    obtain ⟨hwlen, _, hwmo, _⟩ := hspec
    have hi1 : 2 * j0 + 1 < (Classical.choose (hsub_slice p hp)).length := by omega
    have hi2 : 2 * (j0 + 1) < (Classical.choose (hsub_slice p hp)).length := by omega
    have hmo := hwmo (2 * j0 + 1) (by omega)
    dsimp only [w_start, warm_end, wcuts_fn]
    simp only [hp, ↓reduceDIte, hi1, hi2]
    simpa [show 2 * j0 + 1 + 1 = 2 * (j0 + 1) by omega] using hmo
  · intro p hp j0 hj0
    have hspec := Classical.choose_spec (hsub_slice p hp)
    obtain ⟨hwlen, hwrg, _, hwcd⟩ := hspec
    have hi0 : 2 * j0 < (Classical.choose (hsub_slice p hp)).length := by omega
    have h0 := hwrg (2 * j0) hi0
    dsimp only [w_start, w_end, wcuts_fn]
    simp only [hp, ↓reduceDIte, hi0]
    have heq : availGates P K_real ((Classical.choose (hsub_slice p hp))[2 * j0]'hi0).1
        ((Classical.choose (hsub_slice p hp))[2 * j0]'hi0).2 =
        (availGates P K_real (b_start (p + 1)) (b_end (p + 1))).filter
          (fun x => ((Classical.choose (hsub_slice p hp))[2 * j0]'hi0).1 ≤ x ∧
            x < ((Classical.choose (hsub_slice p hp))[2 * j0]'hi0).2) := by
      apply Finset.ext
      intro x
      rw [orig_mem_availGates_iff, Finset.mem_filter, orig_mem_availGates_iff]
      constructor
      · rintro ⟨⟨a1, a2⟩, a3⟩; exact ⟨⟨⟨by omega, by omega⟩, a3⟩, a1, a2⟩
      · rintro ⟨⟨⟨_, _⟩, a3⟩, a1, a2⟩; exact ⟨⟨a1, a2⟩, a3⟩
    rw [heq, hwcd (2 * j0) hi0]
    exact sliceSizes100_get_even K_real L d D p j0 hj0 (by rw [sliceSizes100_length]; omega)
  · intro p hp j0 hj0
    have hspec := Classical.choose_spec (hsub_slice p hp)
    obtain ⟨hwlen, hwrg, hwmo, hwcd⟩ := hspec
    have hi0 : 2 * j0 < (Classical.choose (hsub_slice p hp)).length := by omega
    have hi1 : 2 * j0 + 1 < (Classical.choose (hsub_slice p hp)).length := by omega
    have h0 := hwrg (2 * j0) hi0
    have h1 := hwrg (2 * j0 + 1) hi1
    have hmo := hwmo (2 * j0) (by omega)
    dsimp only [w_end, warm_end, wcuts_fn]
    simp only [hp, ↓reduceDIte, hi0, hi1]
    have hsub : (availGates P K_real (b_start (p + 1)) (b_end (p + 1))).filter
        (fun x => ((Classical.choose (hsub_slice p hp))[2 * j0 + 1]'hi1).1 ≤ x ∧
          x < ((Classical.choose (hsub_slice p hp))[2 * j0 + 1]'hi1).2) ⊆
        availGates P K_real ((Classical.choose (hsub_slice p hp))[2 * j0]'hi0).2
          ((Classical.choose (hsub_slice p hp))[2 * j0 + 1]'hi1).2 := by
      intro x hx
      rw [Finset.mem_filter, orig_mem_availGates_iff] at hx
      rw [orig_mem_availGates_iff]
      exact ⟨⟨by omega, hx.2.2⟩, hx.1.2⟩
    have hcard_eq := hwcd (2 * j0 + 1) hi1
    rw [sliceSizes100_get_odd K_real L d D p j0 hj0 (by rw [sliceSizes100_length]; omega)] at hcard_eq
    have hle := Finset.card_le_card hsub
    dsimp only [K_real, t] at hle hcard_eq
    omega

#print axioms original_prep_schedule_exists
end
end MultiplicationBudget.RollingFourier.Printed100
