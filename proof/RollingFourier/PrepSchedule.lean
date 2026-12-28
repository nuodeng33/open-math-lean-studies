module

public import RollingFourier.StepNumerics

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset Real ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section

/-- Number of rolling levels in preparation `p`: `d 1` for `p = 1`, `d p + 1` (including merge) for `p ≥ 2`. -/
def prepLevels (d : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p ≤ 1 then d p else d p + 1

/-- Target available-gate count in candidate window `(p, j)`: `⌊L_p * K / (64 * j^2)⌋₊`. -/
def targetWinSize (K_real : ℝ) (L : ℕ → ℝ) (p j : ℕ) : ℕ :=
  ⌊L p * K_real / (64 * (j : ℝ) ^ 2)⌋₊

/-- List of alternating `[W_size(p, 1), D, W_size(p, 2), D, ...]` for preparation `p`. -/
def prepSliceSizes (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) : List ℕ :=
  ((List.range (prepLevels d p)).map (fun j0 => [targetWinSize K_real L p (j0 + 1), D])).flatten

lemma prepSliceSizes_length (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) :
    (prepSliceSizes K_real L d D p).length = 2 * prepLevels d p := by
  unfold prepSliceSizes
  induction (prepLevels d p) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp; omega

lemma prepSliceSizes_sum (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p : ℕ) :
    (prepSliceSizes K_real L d D p).sum =
      ∑ j0 ∈ range (prepLevels d p), (targetWinSize K_real L p (j0 + 1) + D) := by
  unfold prepSliceSizes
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

lemma prepSliceSizes_get_even (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p j0 : ℕ)
    (hj0 : j0 < prepLevels d p)
    (hidx : 2 * j0 < (prepSliceSizes K_real L d D p).length) :
    (prepSliceSizes K_real L d D p)[2 * j0]'hidx = targetWinSize K_real L p (j0 + 1) :=
  pairList_get_even (fun k => targetWinSize K_real L p (k + 1)) D (prepLevels d p) j0 hj0 hidx

lemma prepSliceSizes_get_odd (K_real : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) (D p j0 : ℕ)
    (hj0 : j0 < prepLevels d p)
    (hidx : 2 * j0 + 1 < (prepSliceSizes K_real L d D p).length) :
    (prepSliceSizes K_real L d D p)[2 * j0 + 1]'hidx = D :=
  pairList_get_odd (fun k => targetWinSize K_real L p (k + 1)) D (prepLevels d p) j0 hj0 hidx

/-- Harmonic inverse-square sum: `∑ j ∈ range m, 1 / ((j + 1 : ℕ) : ℝ)^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (m : ℕ) :
    (∑ j ∈ range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    have haux2 : ∀ k : ℕ, (∑ j ∈ range (k + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp; norm_num
      | succ k ih =>
        rw [sum_range_succ]
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          have hsub : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
              1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            field_simp [hk1.ne', hk2.ne']; push_cast; ring
          rw [hsub]
          apply one_div_le_one_div_of_le (by positivity)
          have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith only [hle, hk2]
        linarith only [ih, hstep]
    have h := haux2 m
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith only [h, hpos]

private lemma sum_div_pow_two_eq (N g : ℕ) :
    (∑ j ∈ Icc 1 g, (N : ℝ) / (2 : ℝ) ^ j) = (N : ℝ) * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show Icc 1 (g + 1) = insert (g + 1) (Icc 1 g) by
          ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), ih, pow_succ, pow_succ, div_eq_mul_inv, mul_inv,
        one_div, inv_pow]
    ring

/-- Geometric half sum: `∑ j ∈ Icc 1 g, ⌊N / 2^j⌋₊ ≤ N * (1 - 2^(-g))`. -/
lemma sum_floor_div_pow_two_le (N g : ℕ) :
    (∑ j ∈ Icc 1 g, ⌊(N : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) ≤ (N : ℝ) * (1 - (1 / 2 : ℝ) ^ g) := by
  have h1 : (∑ j ∈ Icc 1 g, (⌊(N : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ)) ≤ ∑ j ∈ Icc 1 g, (N : ℝ) / (2 : ℝ) ^ j := by
    apply sum_le_sum
    intro j _
    exact Nat.floor_le (by positivity)
  have h2 := sum_div_pow_two_eq N g
  exact h1.trans h2.le

/-- Lower bound on `∑ j ∈ Icc 1 g, ⌊N / 2^j⌋₊`: at least `N * (1 - 2^(-g)) - g`. -/
lemma sum_floor_div_pow_two_ge (N g : ℕ) :
    (N : ℝ) * (1 - (1 / 2 : ℝ) ^ g) - (g : ℝ) ≤ (∑ j ∈ Icc 1 g, ⌊(N : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) := by
  have h1 : (∑ j ∈ Icc 1 g, ((N : ℝ) / (2 : ℝ) ^ j - 1)) ≤
      ∑ j ∈ Icc 1 g, (⌊(N : ℝ) / (2 : ℝ) ^ j⌋₊ : ℝ) := by
    apply sum_le_sum
    intro j _
    linarith [Nat.lt_floor_add_one ((N : ℝ) / (2 : ℝ) ^ j)]
  have h2 := sum_div_pow_two_eq N g
  have hsum : (∑ j ∈ Icc 1 g, ((N : ℝ) / (2 : ℝ) ^ j - 1)) =
      (N : ℝ) * (1 - (1 / 2 : ℝ) ^ g) - (g : ℝ) := by
    rw [sum_sub_distrib, h2, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  linarith only [h1, hsum]

/-- Universal schedule threshold `S₀_sched := 2 ^ (2 ^ 24)` (written via `rpow` so `logTwo` is instant). -/
def S₀_sched : ℝ := (2 : ℝ) ^ ((2 ^ 24 : ℕ) : ℝ)

lemma S₀_sched_pos : 0 < S₀_sched := Real.rpow_pos_of_pos (by norm_num) _

lemma logTwo_S₀_sched : logTwo S₀_sched = ((2 ^ 24 : ℕ) : ℝ) := by
  unfold S₀_sched logTwo
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2.ne']

lemma S₀_sched_ge_pow (k : ℕ) (hk : k ≤ 2 ^ 24) : (2 : ℝ) ^ k ≤ S₀_sched := by
  unfold S₀_sched
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hk)

/-- Universal dimension threshold `N₀_sched := 2 ^ (8 * S₀_sched)` so `S₀_sched ≤ logTwo n / 8` is non-vacuous
and `n ≥ 2 ^ 10000`. -/
def N₀_sched : ℝ := (2 : ℝ) ^ (8 * S₀_sched)

lemma N₀_sched_ge_pow10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ N₀_sched := by
  unfold N₀_sched
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : (2 : ℝ) ^ (14 : ℕ) ≤ S₀_sched := S₀_sched_ge_pow 14 (by norm_num)
  have h2 : ((10000 : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ (14 : ℕ) := by norm_num
  linarith only [h1, h2]

/-- Complete `SECOND-TERM.md` §2 chronological block & sub-window schedule on `[D, p_cut)`. -/
structure BlockSchedule {K : Type} [Field K] [CharZero K] (P : Route K) (n p_cut : ℕ) (s : ℝ) where
  D : ℕ
  g : ℕ
  N_block : ℕ → ℕ
  L : ℕ → ℝ
  d : ℕ → ℕ
  rem_size : ℕ
  b_start : ℕ → ℕ
  b_end : ℕ → ℕ
  w_start : ℕ → ℕ → ℕ
  w_end : ℕ → ℕ → ℕ
  warm_end : ℕ → ℕ → ℕ
  hD_eq : D = ⌈128 * ((n : ℝ) / logTwo (n : ℝ))⌉₊ + 1
  hg_ge : 1 ≤ g
  hL_eq : ∀ p ∈ Icc 1 g, L p = (N_block p : ℝ) / ((n : ℝ) / logTwo (n : ℝ))
  hd_eq : ∀ p ∈ Icc 1 g, d p = canonD (L p)
  hL_log : ∀ p ∈ Icc 1 g, (2 : ℝ) ^ (22 : ℕ) ≤ logTwo (L p)
  hL_ub : ∀ p ∈ Icc 1 g, L p ≤ logTwo (n : ℝ)
  hL_g_lb : s / 128 ≤ L g
  hscale : ∀ p, 1 ≤ p → p < g → (3 / 2 : ℝ) * L (p + 1) ≤ L p
  hN_sum : (∑ p ∈ Icc 1 g, N_block p) + rem_size = (availGates P ((n : ℝ) / logTwo (n : ℝ)) D p_cut).card
  hN1_half : 2 * N_block 1 ≤ n
  hrem_ub : (rem_size : ℝ) ≤ s * ((n : ℝ) / logTwo (n : ℝ)) / 16
  hb_range : ∀ p ∈ Icc 1 (g + 1), D ≤ b_start p ∧ b_start p < b_end p ∧ b_end p ≤ p_cut
  hb_mono : ∀ p ∈ Icc 1 g, b_end p ≤ b_start (p + 1)
  hb_card : ∀ p ∈ Icc 1 g, (availGates P ((n : ℝ) / logTwo (n : ℝ)) (b_start p) (b_end p)).card = N_block p
  hb_rem_card : (availGates P ((n : ℝ) / logTwo (n : ℝ)) (b_start (g + 1)) (b_end (g + 1))).card = rem_size
  hw_range : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    b_start (p + 1) ≤ w_start p j0 ∧ w_start p j0 < w_end p j0 ∧
    w_end p j0 < warm_end p j0 ∧ warm_end p j0 ≤ b_end (p + 1)
  hw_mono : ∀ p ∈ Icc 1 g, ∀ j0, j0 + 1 < prepLevels d p → warm_end p j0 ≤ w_start p (j0 + 1)
  hw_card : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    (availGates P ((n : ℝ) / logTwo (n : ℝ)) (w_start p j0) (w_end p j0)).card =
      targetWinSize ((n : ℝ) / logTwo (n : ℝ)) L p (j0 + 1)
  hwarm_card : ∀ p ∈ Icc 1 g, ∀ j0 < prepLevels d p,
    D ≤ (availGates P ((n : ℝ) / logTwo (n : ℝ)) (w_end p j0) (warm_end p j0)).card

private lemma mem_availGates_iff {K : Type} [Field K] [CharZero K] (P : Route K) (K_real : ℝ) (a b x : ℕ) :
    x ∈ availGates P K_real a b ↔ (a ≤ x ∧ x < b) ∧ (P.loss ⊤ x : ℝ) ≤ 128 * K_real := by
  unfold availGates; rw [Finset.mem_filter, Finset.mem_Ico]

/-- Existence of the `SECOND-TERM.md` §2 chronological `BlockSchedule` from asymptotic parameters alone. -/
theorem block_schedule_exists {K : Type} [Field K] [CharZero K]
    (P : Route K) (n p_cut : ℕ) (s : ℝ)
    (hn : N₀_sched ≤ (n : ℝ))
    (hs_lo : S₀_sched ≤ s) (hs_hi : s ≤ logTwo (n : ℝ) / 8)
    (hp_cut : p_cut ≤ n) (hp_ge : (7 : ℝ) * (n : ℝ) / 8 ≤ (p_cut : ℝ))
    (hloss_tot : (∑ j ∈ range p_cut, (P.loss ⊤ j : ℝ)) ≤ logTwo (n : ℝ) * ((n : ℝ) / logTwo (n : ℝ)) ^ 2) :
    Nonempty (BlockSchedule P n p_cut s) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hl1, _⟩ := log2_bounds
  set t : ℝ := logTwo (n : ℝ)
  set K_real : ℝ := (n : ℝ) / t
  have hn_10000 : (2 : ℝ) ^ (10000 : ℕ) ≤ (n : ℝ) := N₀_sched_ge_pow10000.trans hn
  have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) :=
    (show (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 7 ≤ 10000)).trans hn_10000)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge100]
  have ht_ge_8S : 8 * S₀_sched ≤ t := by
    dsimp only [t, logTwo]
    have h1 := Real.log_le_log (by unfold N₀_sched; positivity) hn
    unfold N₀_sched at h1
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
    exact (le_div_iff₀ hlog2).2 h1
  have ht_ge10000 : (10000 : ℝ) ≤ t := by
    have h1 : (2 : ℝ) ^ (14 : ℕ) ≤ S₀_sched := S₀_sched_ge_pow 14 (by norm_num)
    linarith only [ht_ge_8S, h1]
  have ht_pos : 0 < t := by linarith only [ht_ge10000]
  have hs_pos : 0 < s := lt_of_lt_of_le S₀_sched_pos hs_lo
  have hK_pos : 0 < K_real := div_pos hn_pos ht_pos
  have hKt : K_real * t = (n : ℝ) := div_mul_cancel₀ _ ht_pos.ne'
  have hK_ge1 : 1 ≤ K_real := by
    have h1 := logTwo_le_rpow (n : ℝ) (1 / 2) hn_pos (by norm_num)
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.log 2 := by linarith only [hl1]
    have ht_le : t ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)]
    have hn12 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hn_ge100 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      have h10 : (10 : ℝ) ^ (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 10 := by norm_num
      linarith only [this, h10]
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have htn : t ≤ (n : ℝ) := by nlinarith only [ht_le, hn12, hsq]
    exact (one_le_div ht_pos).2 htn
  -- Define D, B_all, N_avail
  set D : ℕ := ⌈128 * K_real⌉₊ + 1
  have hD_le : (D : ℝ) ≤ 128 * K_real + 2 := by
    have hceil : (⌈128 * K_real⌉₊ : ℝ) ≤ 128 * K_real + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : (D : ℝ) = (⌈128 * K_real⌉₊ : ℝ) + 1 := by dsimp only [D]; push_cast; rfl
    linarith only [hceil, hcast]
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) / 32 := by
    have h1 : 128 * K_real + 2 ≤ 130 * K_real := by linarith only [hK_ge1]
    have h2 : 130 * K_real ≤ (n : ℝ) / 32 := by
      rw [le_div_iff₀ (by norm_num), ← hKt]
      nlinarith only [ht_ge10000, hK_pos]
    linarith only [hD_le, h1, h2]
  have hD_le_pcut : D ≤ p_cut := by
    have : (D : ℝ) ≤ (p_cut : ℝ) := by linarith only [hD_le_n, hp_ge]
    exact_mod_cast this
  set B_all : Finset ℕ := availGates P K_real D p_cut
  set N_avail : ℕ := B_all.card
  -- Lower bound N_avail ≥ 3 * n / 4
  have hN_avail_ge : (3 : ℝ) * (n : ℝ) / 4 ≤ (N_avail : ℝ) := by
    let U_high := (Ico D p_cut).filter (fun i => 128 * K_real < (P.loss ⊤ i : ℝ))
    have hsplit : (Ico D p_cut).card = B_all.card + U_high.card := by
      have hdisj : Disjoint B_all U_high := by
        rw [disjoint_left]
        intro x hx1 hx2
        have h1 := (mem_filter.1 hx1).2
        have h2 := (mem_filter.1 hx2).2
        linarith only [h1, h2]
      have hunion : B_all ∪ U_high = Ico D p_cut := by
        ext x
        simp only [mem_union, B_all, availGates, U_high, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt (P.loss ⊤ x : ℝ) (128 * K_real) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← hunion, card_union_of_disjoint hdisj]
    have hU_card : (U_high.card : ℝ) ≤ (n : ℝ) / 128 := by
      have h1 : (U_high.card : ℝ) * (128 * K_real) ≤ ∑ i ∈ U_high, (P.loss ⊤ i : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi => (mem_filter.1 hi).2.le
      have hsub : U_high ⊆ range p_cut := fun i hi =>
        mem_range.2 (mem_Ico.1 (filter_subset _ _ hi)).2
      have h2 : ∑ i ∈ U_high, (P.loss ⊤ i : ℝ) ≤ ∑ i ∈ range p_cut, (P.loss ⊤ i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have h3 : (U_high.card : ℝ) * (128 * K_real) ≤ (n : ℝ) * K_real := by
        have : t * K_real ^ 2 = (n : ℝ) * K_real := by rw [← hKt]; ring
        linarith only [h1, h2, hloss_tot, this]
      have h4 : (U_high.card : ℝ) * 128 ≤ (n : ℝ) := by
        nlinarith only [h3, hK_pos]
      linarith only [h4]
    have hIco : (Ico D p_cut).card = p_cut - D := Nat.card_Ico D p_cut
    have hcast : ((p_cut - D : ℕ) : ℝ) = (p_cut : ℝ) - (D : ℝ) := Nat.cast_sub hD_le_pcut
    have hsplitR : (p_cut : ℝ) - (D : ℝ) = (N_avail : ℝ) + (U_high.card : ℝ) := by
      rw [← hcast, ← hIco, hsplit]; push_cast; rfl
    linarith only [hsplitR, hp_ge, hD_le_n, hU_card]
  have hN_avail_le : (N_avail : ℝ) ≤ (n : ℝ) := by
    have h1 : B_all.card ≤ (Ico D p_cut).card := card_le_card (filter_subset _ _)
    rw [Nat.card_Ico] at h1
    have h2 : N_avail ≤ n := h1.trans (Nat.sub_le _ _ |>.trans hp_cut)
    exact_mod_cast h2
  -- Define g, N_block, L, d, rem_size
  set S : ℝ := s * K_real
  have hS_pos : 0 < S := mul_pos hs_pos hK_pos
  have hratio_ge : (384 : ℝ) ≤ 64 * (N_avail : ℝ) / S := by
    rw [le_div_iff₀ hS_pos]
    have hS_le : S ≤ (n : ℝ) / 8 := by
      dsimp only [S]; rw [← hKt]; nlinarith only [hs_hi, hK_pos]
    linarith only [hN_avail_ge, hS_le]
  set g : ℕ := ⌊logTwo (64 * (N_avail : ℝ) / S)⌋₊
  have hg_ge : 1 ≤ g := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    unfold logTwo
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [hratio_ge])
  have h2g_bounds : 32 * (N_avail : ℝ) / S < (2 : ℝ) ^ g ∧ (2 : ℝ) ^ g ≤ 64 * (N_avail : ℝ) / S := by
    have hpos_r : 0 < 64 * (N_avail : ℝ) / S := by linarith only [hratio_ge]
    have hge1_r : 1 ≤ 64 * (N_avail : ℝ) / S := by linarith only [hratio_ge]
    have hlog_nn : 0 ≤ logTwo (64 * (N_avail : ℝ) / S) :=
      div_nonneg (Real.log_nonneg hge1_r) hlog2.le
    have hfl1 : (g : ℝ) ≤ logTwo (64 * (N_avail : ℝ) / S) := Nat.floor_le hlog_nn
    have hfl2 : logTwo (64 * (N_avail : ℝ) / S) - 1 < (g : ℝ) := by
      linarith [Nat.lt_floor_add_one (logTwo (64 * (N_avail : ℝ) / S))]
    have h2eq : (2 : ℝ) ^ (logTwo (64 * (N_avail : ℝ) / S)) = 64 * (N_avail : ℝ) / S := by
      unfold logTwo
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ hlog2.ne', Real.exp_log hpos_r]
    constructor
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hfl2
      rw [Real.rpow_natCast, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, h2eq] at hlt
      have : 64 * (N_avail : ℝ) / S / 2 = 32 * (N_avail : ℝ) / S := by ring
      linarith only [hlt, this]
    · have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl1
      rwa [Real.rpow_natCast, h2eq] at hle
  -- Bound g ≤ 2 * t (actually g ≤ log₂(64 * t / s) ≤ t)
  have hg_le_t : (g : ℝ) ≤ t := by
    have h1 : 64 * (N_avail : ℝ) / S ≤ 64 * t / s := by
      dsimp only [S]
      have hdiv : 64 * (N_avail : ℝ) / (s * K_real) ≤ 64 * (n : ℝ) / (s * K_real) := by gcongr
      refine hdiv.trans_eq ?_
      rw [← hKt]; field_simp [hs_pos.ne', hK_pos.ne']
    have h2 : 64 * t / s ≤ (n : ℝ) := by
      have hs1 : (64 : ℝ) ≤ s := (show (64 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) by norm_num).trans
        ((S₀_sched_ge_pow 6 (by norm_num)).trans hs_lo)
      have hdiv : 64 * t / s ≤ t := by
        rw [div_le_iff₀ hs_pos]; nlinarith only [hs1, ht_pos]
      have htn : t ≤ (n : ℝ) := by rw [← hKt]; nlinarith only [hK_ge1, ht_pos]
      exact hdiv.trans htn
    have hlog_le : logTwo (64 * (N_avail : ℝ) / S) ≤ t := by
      unfold logTwo
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hratio_ge]) (h1.trans h2)) hlog2.le
    exact (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith only [hratio_ge])) hlog2.le)).trans hlog_le
  set N_block : ℕ → ℕ := fun p => ⌊(N_avail : ℝ) / (2 : ℝ) ^ p⌋₊
  set L : ℕ → ℝ := fun p => (N_block p : ℝ) / K_real
  set d : ℕ → ℕ := fun p => canonD (L p)
  -- N_avail / 2^p ≥ S / 64 for p ≤ g
  have hNp_div_lb : ∀ p ∈ Icc 1 g, S / 64 ≤ (N_avail : ℝ) / (2 : ℝ) ^ p := by
    intro p hp
    have hp_le : p ≤ g := (mem_Icc.1 hp).2
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ g := pow_le_pow_right₀ (by norm_num) hp_le
    have h1 : (N_avail : ℝ) / (2 : ℝ) ^ g ≤ (N_avail : ℝ) / (2 : ℝ) ^ p :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2p
    have h2 : S / 64 ≤ (N_avail : ℝ) / (2 : ℝ) ^ g := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hmul := (le_div_iff₀ hS_pos).1 h2g_bounds.2
      linarith only [hmul]
    exact h2.trans h1
  have hL_lb : ∀ p ∈ Icc 1 g, s / 128 ≤ L p := by
    intro p hp
    have hdiv := hNp_div_lb p hp
    have hfl : (N_avail : ℝ) / (2 : ℝ) ^ p - 1 < (N_block p : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N_avail : ℝ) / (2 : ℝ) ^ p)]
    have hS128 : 1 ≤ S / 128 := by
      have hs128 : (128 : ℝ) ≤ s := (show (128 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) by norm_num).trans
        ((S₀_sched_ge_pow 7 (by norm_num)).trans hs_lo)
      dsimp only [S]; nlinarith only [hs128, hK_ge1]
    have hNp_ge : S / 128 ≤ (N_block p : ℝ) := by linarith only [hdiv, hfl, hS128]
    dsimp only [L]
    rw [le_div_iff₀ hK_pos]
    have : s / 128 * K_real = S / 128 := by dsimp only [S]; ring
    linarith only [hNp_ge, this]
  have hL_log : ∀ p ∈ Icc 1 g, (2 : ℝ) ^ (22 : ℕ) ≤ logTwo (L p) := by
    intro p hp
    have h1 := hL_lb p hp
    have hS0 : S₀_sched / 128 ≤ L p := by linarith only [h1, hs_lo]
    have hpow : (2 : ℝ) ^ ((2 ^ 22 : ℕ) : ℝ) ≤ L p := by
      refine le_trans ?_ hS0
      unfold S₀_sched
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) by norm_num,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      norm_num
    have h2 := Real.log_le_log (by positivity) hpow
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h2
    unfold logTwo
    have h3 := (le_div_iff₀ hlog2).2 h2
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h3
  have hL_ub : ∀ p ∈ Icc 1 g, L p ≤ t := by
    intro p hp
    have hp1 : 1 ≤ p := (mem_Icc.1 hp).1
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have hNp_le : (N_block p : ℝ) ≤ (n : ℝ) := by
      have h1 : (N_block p : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ p := Nat.floor_le (by positivity)
      have h2 : (N_avail : ℝ) / (2 : ℝ) ^ p ≤ (N_avail : ℝ) := div_le_self (Nat.cast_nonneg _) h2p
      linarith only [h1, h2, hN_avail_le]
    dsimp only [L]
    rw [div_le_iff₀ hK_pos, mul_comm, hKt]
    exact hNp_le
  have hscale : ∀ p, 1 ≤ p → p < g → (3 / 2 : ℝ) * L (p + 1) ≤ L p := by
    intro p hp1 hpg
    have hdiv := hNp_div_lb (p + 1) (mem_Icc.2 ⟨by omega, hpg⟩)
    have hfl_p : (N_avail : ℝ) / (2 : ℝ) ^ p - 1 < (N_block p : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N_avail : ℝ) / (2 : ℝ) ^ p)]
    have hfl_p1 : (N_block (p + 1) : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) :=
      Nat.floor_le (by positivity)
    have hhalf : (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) = ((N_avail : ℝ) / (2 : ℝ) ^ p) / 2 := by
      rw [pow_succ]; ring
    have hge4 : (4 : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) := by
      have hs256 : (256 : ℝ) ≤ s := (show (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num).trans
        ((S₀_sched_ge_pow 8 (by norm_num)).trans hs_lo)
      have : (4 : ℝ) ≤ S / 64 := by dsimp only [S]; nlinarith only [hs256, hK_ge1]
      linarith only [this, hdiv]
    have hN_step : (3 / 2 : ℝ) * (N_block (p + 1) : ℝ) ≤ (N_block p : ℝ) := by
      linarith only [hfl_p, hfl_p1, hhalf, hge4]
    dsimp only [L]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hN_step hK_pos.le
  -- Sum of N_block and rem_size
  have hsum_cast : ((∑ p ∈ Icc 1 g, N_block p : ℕ) : ℝ) = ∑ p ∈ Icc 1 g, (⌊(N_avail : ℝ) / (2 : ℝ) ^ p⌋₊ : ℝ) := by
    rw [Nat.cast_sum]
  have hsum_le_N : ∑ p ∈ Icc 1 g, N_block p ≤ N_avail := by
    have hR : ((∑ p ∈ Icc 1 g, N_block p : ℕ) : ℝ) ≤ (N_avail : ℝ) := by
      rw [hsum_cast]
      have h1 := sum_floor_div_pow_two_le N_avail g
      have hpos_pow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ g := by positivity
      have hN_nn : (0 : ℝ) ≤ (N_avail : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, hpos_pow, hN_nn]
    exact_mod_cast hR
  set rem_size : ℕ := N_avail - ∑ p ∈ Icc 1 g, N_block p
  have hN_sum : (∑ p ∈ Icc 1 g, N_block p) + rem_size = N_avail := Nat.add_sub_of_le hsum_le_N
  have hrem_lb : (N_avail : ℝ) / (2 : ℝ) ^ g ≤ (rem_size : ℝ) := by
    have hcast : (rem_size : ℝ) = (N_avail : ℝ) - ((∑ p ∈ Icc 1 g, N_block p : ℕ) : ℝ) :=
      Nat.cast_sub hsum_le_N
    rw [hsum_cast] at hcast
    have h1 := sum_floor_div_pow_two_le N_avail g
    have hpow : (N_avail : ℝ) * (1 / 2 : ℝ) ^ g = (N_avail : ℝ) / (2 : ℝ) ^ g := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    linarith only [hcast, h1, hpow]
  have hrem_ub : (rem_size : ℝ) ≤ S / 16 := by
    have hcast : (rem_size : ℝ) = (N_avail : ℝ) - ((∑ p ∈ Icc 1 g, N_block p : ℕ) : ℝ) :=
      Nat.cast_sub hsum_le_N
    rw [hsum_cast] at hcast
    have h1 := sum_floor_div_pow_two_ge N_avail g
    have hpow : (N_avail : ℝ) * (1 / 2 : ℝ) ^ g = (N_avail : ℝ) / (2 : ℝ) ^ g := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    have h2 : (N_avail : ℝ) / (2 : ℝ) ^ g < S / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hS_pos).1 h2g_bounds.1
      linarith only [this]
    have hg_small : (g : ℝ) ≤ S / 32 := by
      -- g ≤ t ≤ n/K? No, K = n/t, and S = s * K ≥ 32 * t since s ≥ S₀_sched and K ≥ t!
      have hK_ge_t : t ≤ K_real := by
        have ht2 : t ^ 2 ≤ (n : ℝ) := by
          have h1 := logTwo_le_rpow (n : ℝ) (1 / 4) hn_pos (by norm_num)
          have h2 : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Real.log 2 := by linarith only [hl1]
          have ht_le : t ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            refine h1.trans ?_
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [h2, Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)]
          have ht2' : t ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have := pow_le_pow_left₀ ht_pos.le ht_le 2
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le] at this
            have h64 : (8 : ℝ) ^ 2 = 64 := by norm_num
            have h12 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
            rwa [h64, h12] at this
          have hn12 : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hn_10000 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
            refine le_trans ?_ h
            have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
            rw [this]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          nlinarith only [ht2', hn12, hsq]
        dsimp only [K_real]; rw [le_div_iff₀ ht_pos]; nlinarith only [ht2]
      have hs32 : (32 : ℝ) ≤ s := (show (32 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) by norm_num).trans
        ((S₀_sched_ge_pow 5 (by norm_num)).trans hs_lo)
      dsimp only [S]; nlinarith only [hg_le_t, hK_ge_t, hs32]
    linarith only [hcast, h1, hpow, h2, hg_small]
  -- Slice [D, p_cut) into g + 1 chronological blocks of sizes [N_block 1, ..., N_block g, rem_size]
  let blockSizes : List ℕ := (List.range g).map (fun i => N_block (i + 1)) ++ [rem_size]
  have hblock_pos : ∀ m ∈ blockSizes, 0 < m := by
    intro m hm
    simp only [blockSizes, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hm
    rcases hm with ⟨i, hi, rfl⟩ | rfl
    · have h1 := hL_lb (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      have hpos : (0 : ℝ) < (N_block (i + 1) : ℝ) := by
        have : 0 < L (i + 1) := lt_of_lt_of_le (by positivity) h1
        dsimp only [L] at this; exact (div_pos_iff_of_pos_right hK_pos).1 this
      exact_mod_cast hpos
    · have h1 := hNp_div_lb g (mem_Icc.2 ⟨hg_ge, le_rfl⟩)
      have hpos : (0 : ℝ) < (rem_size : ℝ) := lt_of_lt_of_le (by positivity) (h1.trans hrem_lb)
      exact_mod_cast hpos
  have hblock_sum : blockSizes.sum ≤ B_all.card := by
    simp only [blockSizes, List.sum_append, List.sum_singleton]
    have hmap : ((List.range g).map (fun i => N_block (i + 1))).sum = ∑ p ∈ Icc 1 g, N_block p := by
      clear hblock_pos
      induction g with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
            show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]
        omega
    rw [hmap, hN_sum]
  obtain ⟨bcuts, hblen, hbrange, hbmono, hbcard⟩ :=
    sliceInterval B_all D p_cut (filter_subset _ _) blockSizes hblock_pos hblock_sum
  have hblen_eq : bcuts.length = g + 1 := by simp [blockSizes] at hblen; exact hblen
  let b_start : ℕ → ℕ := fun p => if hp : 1 ≤ p ∧ p ≤ g + 1 then (bcuts[p - 1]'(by omega)).1 else D
  let b_end : ℕ → ℕ := fun p => if hp : 1 ≤ p ∧ p ≤ g + 1 then (bcuts[p - 1]'(by omega)).2 else p_cut
  have hb_avail_eq : ∀ p (hp : 1 ≤ p ∧ p ≤ g + 1),
      availGates P K_real (b_start p) (b_end p) =
        B_all.filter (fun x => (bcuts[p - 1]'(by omega)).1 ≤ x ∧ x < (bcuts[p - 1]'(by omega)).2) := by
    intro p hp
    have hrg := hbrange (p - 1) (by omega)
    ext x
    simp only [b_start, b_end, hp, and_self, ↓reduceDIte, availGates, B_all, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h1, h2⟩
    · rintro ⟨⟨⟨_, _⟩, h3⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hb_card_p : ∀ p ∈ Icc 1 g, (availGates P K_real (b_start p) (b_end p)).card = N_block p := by
    intro p hp
    have ⟨hp1, hpg⟩ := mem_Icc.1 hp
    rw [hb_avail_eq p ⟨hp1, by omega⟩, hbcard (p - 1) (by omega)]
    have hidx : p - 1 < ((List.range g).map (fun i => N_block (i + 1))).length := by simp; omega
    simp only [blockSizes]
    rw [List.getElem_append_left hidx]
    simp [show p - 1 + 1 = p by omega]
  have hb_rem_card : (availGates P K_real (b_start (g + 1)) (b_end (g + 1))).card = rem_size := by
    rw [hb_avail_eq (g + 1) ⟨by omega, le_rfl⟩]; simp only [Nat.add_sub_cancel]; rw [hbcard g (by omega)]
    simp only [blockSizes]
    rw [List.getElem_append_right (by simp)]
    simp
  -- Inside each block p + 1 (p ∈ Icc 1 g), slice into 2 * prepLevels d p sub-windows
  have hsub_slice : ∀ p ∈ Icc 1 g,
      ∃ (wcuts : List (ℕ × ℕ)) (hwlen : wcuts.length = 2 * prepLevels d p),
        (∀ i (hi : i < wcuts.length),
          b_start (p + 1) ≤ (wcuts[i]).1 ∧ (wcuts[i]).1 < (wcuts[i]).2 ∧ (wcuts[i]).2 ≤ b_end (p + 1)) ∧
        (∀ i (hi : i + 1 < wcuts.length), (wcuts[i]).2 ≤ (wcuts[i + 1]).1) ∧
        (∀ i (hi : i < wcuts.length),
          (availGates P K_real (b_start (p + 1)) (b_end (p + 1)) |>.filter
            (fun x => (wcuts[i]).1 ≤ x ∧ x < (wcuts[i]).2)).card =
            (prepSliceSizes K_real L d D p)[i]'(by rw [prepSliceSizes_length]; omega)) := by
    intro p hp
    have ⟨hp1, hpg⟩ := mem_Icc.1 hp
    have hLp_log := hL_log p hp
    have hLp_pos : 0 < L p := lt_of_lt_of_le (by positivity) (hL_lb p hp)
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
    have hpos_sz : ∀ m ∈ prepSliceSizes K_real L d D p, 0 < m := by
      intro m hm
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
      rw [prepSliceSizes_length] at hidx
      rcases Nat.even_or_odd' idx with ⟨j0, rfl | rfl⟩
      · rw [prepSliceSizes_get_even K_real L d D p j0 (by omega) (by rw [prepSliceSizes_length]; omega)]
        unfold targetWinSize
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
        have hL34 : (64 * 4096 : ℝ) ≤ (L p) ^ (3 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hLp_100 (by norm_num : (0 : ℝ) ≤ 3 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
          refine le_trans ?_ h
          have : (64 * 4096 : ℝ) = (2 : ℝ) ^ (18 : ℝ) := by norm_num
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hpos14 : 0 ≤ (L p) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLp_pos.le _
        have hstep : 64 * ((j0 + 1 : ℕ) : ℝ) ^ 2 ≤ L p := by
          calc 64 * ((j0 + 1 : ℕ) : ℝ) ^ 2
              ≤ 64 * (4096 * (L p) ^ (1 / 4 : ℝ)) := by nlinarith only [hj2, h64]
            _ = (64 * 4096 : ℝ) * (L p) ^ (1 / 4 : ℝ) := by ring
            _ ≤ (L p) ^ (3 / 4 : ℝ) * (L p) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hL34 hpos14
            _ = (L p) ^ (1 / 4 : ℝ) * (L p) ^ (3 / 4 : ℝ) := by ring
            _ = L p := hmul.symm
        nlinarith only [hstep, hLp_pos, hK_ge1]
      · rw [prepSliceSizes_get_odd K_real L d D p j0 (by omega) (by rw [prepSliceSizes_length]; omega)]
        dsimp only [D]; omega
    have hsum_sz : (prepSliceSizes K_real L d D p).sum ≤
        (availGates P K_real (b_start (p + 1)) (b_end (p + 1))).card := by
      -- Sum ≤ L_p * K / 32 + (3 * logTwo L_p + 1) * (128 * K + 2) ≤ L_p * K / 8 ≤ block (p+1) card
      have hcard_next : L p * K_real / 4 ≤ ((availGates P K_real (b_start (p + 1)) (b_end (p + 1))).card : ℝ) := by
        by_cases hlt : p < g
        · rw [hb_card_p (p + 1) (mem_Icc.2 ⟨by omega, hlt⟩)]
          have h1 := hNp_div_lb (p + 1) (mem_Icc.2 ⟨by omega, hlt⟩)
          have hfl1 : (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) - 1 < (N_block (p + 1) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((N_avail : ℝ) / (2 : ℝ) ^ (p + 1))]
          have hflp : (N_block p : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ p := Nat.floor_le (by positivity)
          have hhalf : (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) = ((N_avail : ℝ) / (2 : ℝ) ^ p) / 2 := by
            rw [pow_succ]; ring
          have hLpK : L p * K_real = (N_block p : ℝ) := div_mul_cancel₀ _ hK_pos.ne'
          have hge4 : (4 : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ (p + 1) := by
            have hs256 : (256 : ℝ) ≤ s := (show (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num).trans
              ((S₀_sched_ge_pow 8 (by norm_num)).trans hs_lo)
            have : (4 : ℝ) ≤ S / 64 := by dsimp only [S]; nlinarith only [hs256, hK_ge1]
            linarith only [this, h1]
          linarith only [hfl1, hflp, hhalf, hLpK, hge4]
        · have heq : p = g := by omega
          subst heq
          rw [hb_rem_card]
          have hflp : (N_block g : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ g := Nat.floor_le (by positivity)
          have hLpK : L g * K_real = (N_block g : ℝ) := div_mul_cancel₀ _ hK_pos.ne'
          linarith only [hrem_lb, hflp, hLpK]
      have hR : ((prepSliceSizes K_real L d D p).sum : ℝ) ≤ L p * K_real / 4 := by
        rw [prepSliceSizes_sum, Nat.cast_sum]
        have h1 : (∑ j0 ∈ range (prepLevels d p), ((targetWinSize K_real L p (j0 + 1) + D : ℕ) : ℝ)) ≤
            (∑ j0 ∈ range (prepLevels d p), (L p * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2) + (D : ℝ))) := by
          apply sum_le_sum
          intro j0 _
          rw [Nat.cast_add]
          unfold targetWinSize
          have hnn : (0 : ℝ) ≤ L p * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2) := by positivity
          linarith only [Nat.floor_le hnn]
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h1
        have hsum_w : (∑ j0 ∈ range (prepLevels d p), L p * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2)) ≤
            L p * K_real / 32 := by
          have hfac : ∀ j0, L p * K_real / (64 * ((j0 + 1 : ℕ) : ℝ) ^ 2) =
              (L p * K_real / 64) * (1 / ((j0 + 1 : ℕ) : ℝ) ^ 2) := fun j0 => by ring
          simp_rw [hfac, ← mul_sum]
          have h2 := sum_inv_sq_le_two (prepLevels d p)
          have hpos : 0 ≤ L p * K_real / 64 := by positivity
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
        (prepSliceSizes K_real L d D p) hpos_sz hsum_sz
    refine ⟨wcuts, by rw [hwlen, prepSliceSizes_length], hwrg, hwmo, fun i hi => ?_⟩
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
  refine ⟨⟨D, g, N_block, L, d, rem_size, b_start, b_end, w_start, w_end, warm_end,
    rfl, hg_ge, fun _ _ => rfl, fun _ _ => rfl, hL_log, hL_ub, hL_lb g (mem_Icc.2 ⟨hg_ge, le_rfl⟩),
    hscale, hN_sum, by
      have h1 : (N_block 1 : ℝ) ≤ (N_avail : ℝ) / 2 := by
        simpa [N_block] using Nat.floor_le (by positivity : (0 : ℝ) ≤ (N_avail : ℝ) / (2 : ℝ) ^ (1 : ℕ))
      have h2 : (2 * N_block 1 : ℝ) ≤ (n : ℝ) := by linarith only [h1, hN_avail_le]
      exact_mod_cast h2, hrem_ub, ?_, ?_, hb_card_p, hb_rem_card, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    have ⟨hp1, hpg1⟩ := mem_Icc.1 hp
    simp only [b_start, b_end, hp1, hpg1, and_self, ↓reduceDIte]
    exact hbrange (p - 1) (by omega)
  · intro p hp
    have ⟨hp1, hpg⟩ := mem_Icc.1 hp
    have h1 : 1 ≤ p ∧ p ≤ g + 1 := ⟨hp1, by omega⟩
    have h2 : 1 ≤ p + 1 ∧ p + 1 ≤ g + 1 := ⟨by omega, by omega⟩
    simp only [b_start, b_end, h1, h2, and_self, ↓reduceDIte]
    simpa [show p - 1 + 1 = p + 1 - 1 by omega] using hbmono (p - 1) (by omega)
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
      rw [mem_availGates_iff, Finset.mem_filter, mem_availGates_iff]
      constructor
      · rintro ⟨⟨a1, a2⟩, a3⟩; exact ⟨⟨⟨by omega, by omega⟩, a3⟩, a1, a2⟩
      · rintro ⟨⟨⟨_, _⟩, a3⟩, a1, a2⟩; exact ⟨⟨a1, a2⟩, a3⟩
    rw [heq, hwcd (2 * j0) hi0]
    exact prepSliceSizes_get_even K_real L d D p j0 hj0 (by rw [prepSliceSizes_length]; omega)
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
      rw [Finset.mem_filter, mem_availGates_iff] at hx
      rw [mem_availGates_iff]
      exact ⟨⟨by omega, hx.2.2⟩, hx.1.2⟩
    have hcard_eq := hwcd (2 * j0 + 1) hi1
    rw [prepSliceSizes_get_odd K_real L d D p j0 hj0 (by rw [prepSliceSizes_length]; omega)] at hcard_eq
    have hle := Finset.card_le_card hsub
    dsimp only [K_real, t] at hle hcard_eq
    omega

end
end MultiplicationBudget.RollingFourier
