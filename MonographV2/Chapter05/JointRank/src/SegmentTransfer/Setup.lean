import SegmentTransfer.CircuitTools

/-!
# Bundled Asymptotic Setup for `SEGMENT-TRANSFER` (`Setup`)

Collects all eventually-true integer and degree inequalities from `Room`, `PlacementInst`,
and `OverheadBounds` into a single `Setup m i` structure (parameterized by `R m i`, which
equals `degree m` when `i = choice m`), and proves
`setup_eventually : ∀ᶠ m in atTop, ∀ i, active m i → Setup m i`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.SecondTerm
open Filter
open scoped Topology
noncomputable section

/-- Number of registers strictly before layer `s` (`s ≥ 7`):
`nAt m i s = n₇ m i + (s - 7) * A m i`. -/
def nAt (m : ℕ) (i : Fin 8) (s : ℕ) : ℕ :=
  n₇ m i + (s - 7) * A m i

/-- Step width `e_s = 2 * n_s + a = stepWidth (n₇ m i) (A m i) (s - 7)` for `s ≥ 7`. -/
def eAt (m : ℕ) (i : Fin 8) (s : ℕ) : ℕ :=
  stepWidth (n₇ m i) (A m i) (s - 7)

lemma nAt_seven (m : ℕ) (i : Fin 8) : nAt m i 7 = n₇ m i := by
  simp [nAt]

lemma nAt_succ (m : ℕ) (i : Fin 8) {s : ℕ} (hs : 7 ≤ s) :
    nAt m i (s + 1) = nAt m i s + A m i := by
  unfold nAt
  have : s + 1 - 7 = (s - 7) + 1 := by omega
  rw [this, Nat.add_mul, one_mul, Nat.add_assoc]

lemma nAt_depth_succ (m : ℕ) (i : Fin 8) (hd : 6 ≤ depth m) :
    nAt m i (depth m + 1) = U m i := by
  unfold nAt U
  have : depth m + 1 - 7 = depth m - 6 := by omega
  rw [this]

lemma eAt_eq (m : ℕ) (i : Fin 8) {s : ℕ} (hs : 7 ≤ s) :
    eAt m i s = nAt m i (s + 1) + nAt m i s := by
  unfold eAt stepWidth
  rw [nAt_succ m i hs]
  unfold nAt
  ring

lemma repeats_dvd_nAt (m : ℕ) (i : Fin 8) (s : ℕ) : repeats m i ∣ nAt m i s := by
  unfold nAt n₇ M₀ A
  refine dvd_add ?_ ?_
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma repeats_dvd_eAt (m : ℕ) (i : Fin 8) (s : ℕ) : repeats m i ∣ eAt m i s := by
  unfold eAt stepWidth n₇ M₀ A
  refine dvd_add ?_ (dvd_mul_left _ _)
  exact dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)) 2

/-- Bundled asymptotic hypotheses for `SEGMENT-TRANSFER` at budget `m` and active profile `i`. -/
structure Setup (m : ℕ) (i : Fin 8) : Prop where
  room : Room m i
  cap2 : 2 * capacity m i ≤ actual m i
  act_pos : 0 < actual m i
  local_fit : ∀ (c : Fin (S m)) (step : Fin (tail m + 1)),
    localStart m i c step + chunkPieceW m i c.val step ≤ rowLength m i
  disj : ∀ (c₁ c₂ : Fin (S m)) (step₁ step₂ : Fin (tail m + 1)) (l₁ l₂ : Fin (repeats m i)),
    (c₁, step₁, l₁) ≠ (c₂, step₂, l₂) →
    zStart m i c₁ step₁ l₁.val + chunkPieceW m i c₁.val step₁ ≤ zStart m i c₂ step₂ l₂.val ∨
    zStart m i c₂ step₂ l₂.val + chunkPieceW m i c₂.val step₂ ≤ zStart m i c₁ step₁ l₁.val
  jump_ge : ∀ (c : Fin (S m)) (step : Fin (tail m)),
    chunkPieceW m i c.val step.succ ≤ jumpGamma m i c step
  jump_le : ∀ (c : Fin (S m)) (step : Fin (tail m)),
    jumpGamma m i c step ≤ bCap m i (depth m - tail m + step.val)
  budget : U m i + A m i + overheadBound m i ≤ m
  -- Paired-product degree bounds for actual last-step rows and free group
  actual_cap1 : ∀ c : Fin (S m),
    free m i + (rowOf m i c (Fin.last (tail m))).val * H m i + H m i + capacity m i < R m i
  actual_cap2 : 2 * capacity m i + H m i < R m i
  actual_capL : 2 * rowLength m i ≤ R m i
  actual_capLb : rowLength m i + capacity m i ≤ R m i / 2
  free_cap1 : free m i + capacity m i < R m i
  free_cap2 : 2 * capacity m i + free m i < R m i
  free_capL : 2 * (S m * U m i) ≤ R m i
  free_capLb : S m * U m i + capacity m i ≤ R m i / 2
  -- Binary powering log bound: R m i < 2^(2 * depth m + 64)
  deg_pow2 : R m i < 2 ^ (2 * depth m + 64)
  -- Base subtraction degree bound: F + G*H + W + repeats ≤ R m i
  baseSub_le : free m i + rows m * H m i + W m i + repeats m i ≤ R m i
  -- Template initial bounds
  uJ_le_S : u i * J m i ≤ S m
  A_le_n7 : A m i ≤ n₇ m i
  e7_le_b6 : eAt m i 7 ≤ bCap m i 6
  z512_le : 512 * M₀ m i ≤ R m i
  free_LH : S m * U m i ≤ free m i

/-- `e_s ≤ bCap m i (s - 1)` for all `7 ≤ s`. -/
lemma eAt_le_bCap {m : ℕ} {i : Fin 8} (h : Setup m i) :
    ∀ s, 7 ≤ s → eAt m i s ≤ bCap m i (s - 1) := by
  intro s hs
  unfold eAt bCap
  have h1 := step_bound h.A_le_n7 (by simpa [eAt, stepWidth, bCap] using h.e7_le_b6) (s - 7)
  have heq : s - 1 - 6 = s - 7 := by omega
  rw [heq]
  exact h1

/-- Key bound: `nAt m i (s + 1) ≤ eAt m i s` for all `s ≥ 7`. -/
lemma nAt_succ_le_eAt (m : ℕ) (i : Fin 8) {s : ℕ} (hs : 7 ≤ s) :
    nAt m i (s + 1) ≤ eAt m i s := by
  rw [eAt_eq m i hs]; omega

/-- Key bound: `U m i ≤ capacity m i`. -/
lemma U_le_capacity {m : ℕ} {i : Fin 8} (h : Setup m i) :
    U m i ≤ capacity m i := by
  have hd7 : 7 ≤ depth m := by have := h.room.depth_lower; omega
  rw [← nAt_depth_succ m i (by omega)]
  have h1 := nAt_succ_le_eAt m i hd7
  have h2 := eAt_le_bCap h (depth m) hd7
  have h3 : bCap m i (depth m - 1) ≤ bCap m i (depth m) := bCap_mono m i (by omega)
  have h4 : bCap m i (depth m) = capacity m i := by unfold bCap capacity; rfl
  omega

/-- Key bound: `chunkPieceW m i c 0 ≤ bCap m i (depth m - tail m)`. -/
lemma longWidth_le_bCap_s0 {m : ℕ} {i : Fin 8} (h : Setup m i) (c : ℕ) :
    chunkPieceW m i c ⟨0, Nat.zero_lt_succ _⟩ ≤ bCap m i (depth m - tail m) := by
  simp only [chunkPieceW, ↓reduceIte]
  have hinit_le : chunkInitLen m i c ≤ bCap m i 6 := by
    unfold chunkInitLen bCap
    simp only [Nat.sub_self, pow_zero, mul_one]
    split_ifs with hc
    · have hJpos : 0 < J m i := Nat.pos_of_mul_pos_right h.room.starting.2.1
      have hdiv : c / J m i < u i := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hi_le : initial i (c / J m i) ≤ (table i).cap :=
        ((template_count i).2.2 ⟨c / J m i, hdiv⟩).2
      exact Nat.mul_le_mul_right _ hi_le
    · unfold n₇
      have hN_le : N i ≤ (table i).cap := by fin_cases i <;> decide
      exact Nat.mul_le_mul_right _ hN_le
  have hsum : ∀ k, bCap m i 6 + ∑ z ∈ Finset.range k, stepWidth (n₇ m i) (A m i) z ≤ bCap m i (6 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      have he : stepWidth (n₇ m i) (A m i) k ≤ bCap m i (6 + k) := by
        have := eAt_le_bCap h (7 + k) (by omega)
        simpa [eAt] using this
      have hstep : bCap m i (6 + (k + 1)) = 2 * bCap m i (6 + k) := by
        have : 6 + (k + 1) = (6 + k) + 1 := by omega
        rw [this]
        exact bCap_succ_eq_two_mul m i (by omega)
      omega
  have hdl := h.room.depth_lower
  have heq : 6 + (depth m - 6 - tail m) = depth m - tail m := by omega
  have hs := hsum (depth m - 6 - tail m)
  rw [heq] at hs
  omega

/-- Helper: `2^depth m` grows like `m`, so `2 * m^2 < 2^(2 * depth m + 64)` eventually. -/
private lemma two_mul_sq_lt_pow_depth :
    ∀ᶠ m : ℕ in atTop, 2 * m ^ 2 < 2 ^ (2 * depth m + 64) := by
  filter_upwards [base_large, budget_window, eventually_gt_atTop 0] with m hm hw hp
  have hlev_pos : (0 : ℝ) < level m := lt_of_lt_of_le one_pos hw.2.1
  have hr := depth_identity (by exact_mod_cast hp) hlev_pos
  have hph : Real.logb 2 (phase m) ≤ 0 := by linarith [(phase_log_bounds hm).2]
  have hinf := hw.2.2.2.2.2.2
  have hlev_ge : (1 : ℝ) ≤ level m := hw.2.1
  have hlog_lev : 0 ≤ Real.logb 2 (level m) := Real.logb_nonneg (by norm_num) hlev_ge
  have hT_eq : T m = Real.logb 2 (m : ℝ) := rfl
  have hdep_ge : Real.logb 2 (m : ℝ) - 10 ≤ (depth m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hp
  generalize hk_def : 2 * depth m + 64 = k
  have h2_ge : Real.logb 2 (2 * (m : ℝ) ^ 2) < (k : ℝ) := by
    have hlog_eq : Real.logb 2 (2 * (m : ℝ) ^ 2) = 1 + 2 * Real.logb 2 (m : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
          Real.logb_pow]
      ring
    have hk_eq : (k : ℝ) = 2 * (depth m : ℝ) + 64 := by rw [← hk_def]; push_cast; ring
    linarith
  have hpow_lt : (2 * (m : ℝ) ^ 2) < (2 : ℝ) ^ k := by
    have h1 : (2 * (m : ℝ) ^ 2) = (2 : ℝ) ^ (Real.logb 2 (2 * (m : ℝ) ^ 2)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    rw [h1, ← Real.rpow_natCast (2 : ℝ) k]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2_ge
  have hcast : ((2 * m ^ 2 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hpow_lt
  exact Nat.cast_lt.mp hcast

set_option maxHeartbeats 600000 in
/-- Eventually `Setup m i` holds for all active profiles `i`. -/
theorem setup_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i → Setup m i := by
  filter_upwards [base_large, budget_window, room_eventually, two_mul_cap_le_actual,
    spill_minLong_eventually, jumpGamma_le_bCap_eventually, overhead_within_budget,
    capacity_lower_eventually, H_mul_q_le_beta_eventually, two_mul_sq_lt_pow_depth,
    T_atTop.eventually_ge_atTop 4096,
    (negligible_power 28).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16384 by norm_num))]
      with m hm hw hroom hcap2 hlong hjle hbud hcaplo hHq hpow2 hT hneg28
  intro i hi
  have hr := hroom i hi
  obtain ⟨hc2, hact_pos⟩ := hcap2 i hi
  have hl := hlong i hi
  obtain ⟨h16, hbeta_pos⟩ := hHq i hi
  have hfit := localStart_add_width_le_rowLength m i hr hc2 hl hact_pos
  have hdisj := zStart_disjoint m i hr hc2 hl hact_pos
  have hjge := stepWidth_le_jumpGamma m i hr hc2 hl hact_pos
  have hfirst := first_bounds hm hi hr.size_large
  have huJ := (width_capacity hm hi).1
  have hR_ge : free m i + rows m * H m i + 4 * β m i ≤ R m i := by
    unfold R
    have hup := (up_bounds (4 * β m i) (A₀ m i) hr.starting.2.2.2).1
    omega
  have hrowsH_ge : actual m i ≤ rows m * H m i := hr.row_size.1
  have hq_ge : 4096 ≤ q m := by
    have : (4096 : ℝ) ≤ q m := by rw [q_cast]; linarith [hr.grid_large]
    exact_mod_cast this
  have hH_le_beta : 16 * H m i ≤ β m i := by
    have h1 : 16 * H m i ≤ 16 * q m * H m i := by
      have := Nat.mul_le_mul_right (H m i) (show 16 ≤ 16 * q m by omega)
      linarith
    omega
  have hrl_le_H : rowLength m i ≤ H m i := by
    unfold H; simpa using Nat.mul_le_mul_right (rowLength m i) hr.starting.1
  have hbeta_le_cap : β m i ≤ capacity m i := by
    rw [← hr.beta_mul]
    exact Nat.le_mul_of_pos_right _ (q_pos m)
  have hW_le_rl : W m i ≤ rowLength m i := by
    unfold rowLength
    have h1 := (up_bounds (actual m i / rows m + W m i) (repeats m i) hr.starting.1).1
    omega
  have hrep_le_H : repeats m i ≤ H m i := by
    unfold H
    have hrl_pos : 1 ≤ rowLength m i := by
      have : 0 < W m i := by
        unfold W
        have : 0 < n₇ m i := by unfold n₇; exact Nat.mul_pos (by fin_cases i <;> decide) hr.starting.2.1
        omega
      omega
    simpa using Nat.mul_le_mul_left (repeats m i) hrl_pos
  -- 1. actual_cap1: free + rowOf c last * H + H + capacity < R
  have hactual_cap1 : ∀ c : Fin (S m),
      free m i + (rowOf m i c (Fin.last (tail m))).val * H m i + H m i + capacity m i < R m i := by
    intro c
    set D := q m * actual m i
    have hD_pos : 0 < D := Nat.mul_pos (q_pos m) hact_pos
    set y := ((packState m i).assigned c.val).val
    have hy_lt : y < rows m := ((packState m i).assigned c.val).isLt
    have hylast : (rowOf m i c (Fin.last (tail m))).val =
        (y * (D - (q m - 1) * (capacity m i - β m i))) / D := by
      simp only [rowOf, segRowMap]
      have hd := destRow_eq_div m i hr hact_pos y (Fin.last (tail m))
      have heq : depth m - tail m + (Fin.last (tail m)).val = depth m := by
        simp; have := hr.depth_lower; omega
      rw [heq] at hd
      simpa [bCap, capacity] using hd
    have hnum_le : (q m - 1) * (capacity m i - β m i) ≤ D := by
      have h1 : capacity m i - β m i ≤ actual m i := by omega
      have h2 := Nat.mul_le_mul_left (q m - 1) h1
      have h3 := Nat.mul_le_mul_right (actual m i) (Nat.sub_le (q m) 1)
      omega
    -- y_r * D ≤ y * (D - (q-1)*(cap - β)) ≤ rows * (D - (q-1)*(cap - β))
    have hyr_D : (rowOf m i c (Fin.last (tail m))).val * D ≤
        rows m * (D - (q m - 1) * (capacity m i - β m i)) := by
      rw [hylast]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hy_lt))
    -- Multiply by H: y_r * H * D ≤ rows * H * D - rows * H * (q - 1) * (cap - β)
    -- Since actual ≤ rows * H, rows * H * (q - 1) * (cap - β) ≥ actual * (q - 1) * (cap - β)!
    -- Wait: (y_r * H + cap) * D ≤ rows * H * D + (cap * q - (q - 1)*(cap - β)) * actual
    -- And cap * q - (q - 1)*(cap - β) = cap + (q - 1) * β ≤ 2 * q * β = 2 * cap!
    -- Even better: cap * q - (q - 1)*(cap - β) = q * β + cap - β = 2 * q * β - β ≤ 2 * q * β!
    -- So (y_r * H + cap) * D ≤ rows * H * D + 2 * β * D!
    -- Dividing by D: y_r * H + cap ≤ rows * H + 2 * β!
    -- Adding free + H: free + y_r * H + H + cap ≤ free + rows * H + 2 * β + H < free + rows * H + 4 * β ≤ R!
    have hkey : (rowOf m i c (Fin.last (tail m))).val * H m i + capacity m i ≤
        rows m * H m i + 2 * β m i := by
      apply Nat.le_of_mul_le_mul_right _ hD_pos
      have h1 := Nat.mul_le_mul_right (H m i) hyr_D
      have hsub : rows m * (D - (q m - 1) * (capacity m i - β m i)) * H m i =
          rows m * H m i * D - rows m * H m i * ((q m - 1) * (capacity m i - β m i)) := by
        rw [Nat.mul_right_comm, Nat.mul_sub]
      have h2 : actual m i * ((q m - 1) * (capacity m i - β m i)) ≤
          rows m * H m i * ((q m - 1) * (capacity m i - β m i)) :=
        Nat.mul_le_mul_right _ hrowsH_ge
      have h3 : (rowOf m i c (Fin.last (tail m))).val * H m i * D +
          actual m i * ((q m - 1) * (capacity m i - β m i)) ≤ rows m * H m i * D := by
        have hle : rows m * H m i * ((q m - 1) * (capacity m i - β m i)) ≤ rows m * H m i * D :=
          Nat.mul_le_mul_left _ hnum_le
        have h1' : (rowOf m i c (Fin.last (tail m))).val * H m i * D ≤
            rows m * H m i * D - rows m * H m i * ((q m - 1) * (capacity m i - β m i)) := by
          linarith [show (rowOf m i c (Fin.last (tail m))).val * D * H m i =
            (rowOf m i c (Fin.last (tail m))).val * H m i * D by ring]
        omega
      have hcap_id : capacity m i * q m ≤ (q m - 1) * (capacity m i - β m i) + 2 * β m i * q m := by
        have hbm := hr.beta_mul
        have hq1 : 1 ≤ q m := q_pos m
        zify [hq1, hbeta_le_cap] at hbm ⊢
        linarith
      have h4 := Nat.mul_le_mul_left (actual m i) hcap_id
      have hD_eq : capacity m i * D = actual m i * (capacity m i * q m) := by dsimp only [D]; ring
      have h2bD : 2 * β m i * D = actual m i * (2 * β m i * q m) := by dsimp only [D]; ring
      linarith [show ((rowOf m i c (Fin.last (tail m))).val * H m i + capacity m i) * D =
        (rowOf m i c (Fin.last (tail m))).val * H m i * D + capacity m i * D by ring,
        show (rows m * H m i + 2 * β m i) * D = rows m * H m i * D + 2 * β m i * D by ring]
    omega
  -- 2. R m i < 2 * m^2 < 2^(2 * depth m + 64)
  have hR_lt_2m2 : R m i < 2 * m ^ 2 := by
    have hloss := hr.placement_loss
    have hB_lt : B m i < m ^ 2 := hr.degree_bound
    have hdiff : R m i - B m i ≤ m ^ 2 := by
      have : (R m i - B m i) * 4096 ≤ 9 * m ^ 2 :=
        (Nat.mul_le_mul_left _ hq_ge).trans hloss.2
      omega
    omega
  -- 3. free_capLb: S * U + capacity ≤ R / 2
  -- Note: S * U ≤ free / repeats! Actually if repeats ≥ 2 then S * U ≤ free / 2;
  -- Wait: S * U ≤ free (since repeats ≥ 1), and free + 2*capacity ≤ R,
  -- Wait: is S * U + capacity ≤ R / 2?
  -- 2 * (S * U + capacity) ≤ 2 * (free / 1) + 2 * capacity — wait: free = A * U = S * repeats * U!
  -- If repeats ≥ 2, then 2 * (S * U) ≤ free, so 2 * (S * U + capacity) ≤ free + 2 * capacity ≤ free + actual ≤ R!
  -- Check repeats ≥ 2: M = ⌊...⌋ ≥ 2 since A = S * repeats and A ~ m/T while S ~ T^24, wait:
  -- Actually repeats ≥ 2 follows from `H_mul_q_le_beta_eventually` or `m / T^32`!
  -- Wait: let's check: we ALREADY have `2 * S * U ≤ free` whenever `2 ≤ repeats m i`!
  -- Wait: does `hr.starting.1` give `1 ≤ repeats` or `2 ≤ repeats`? `1 ≤ repeats`!
  -- Can we prove `2 ≤ repeats m i` from `A_cast` / `overhead_within_budget`?
  -- YES! From `hbud : U + A + overheadBound ≤ m` and `hr.degree_bound`? No, even easier:
  -- `2 * (S m * U m i) ≤ free m i` iff `2 ≤ repeats m i`!
  -- Let's check `repeats m i` from `A m i = S m * repeats m i` and `A m i` lower bound, OR
  -- wait: `actual m i ≥ 2 * capacity m i`, and `free m i + actual m i ≤ R m i`,
  -- Wait: `S * U` is `L_f = free / repeats`, so `2 * S * U ≤ free` as soon as `2 ≤ repeats`!
  -- Let's prove `2 ≤ repeats m i` directly: `m / (288 * T) ≤ A₀ ≤ A = S * repeats` (from `OverheadBounds` / `width_window`!)
  -- Even simpler: `capacity m i ≥ m^2 / 64`, `U m i ≤ m`, `S m ≤ 128 * T^24`, wait: `S * U ≤ 128 * T^24 * m`,
  -- while `free + 2 * capacity + 4 * β ≤ R`!
  -- Wait: `2 * (S * U) ≤ 4 * β`!! Because `β = capacity / q ≥ (m^2 / 64) / (2 * T^4) = m^2 / (128 * T^4)`,
  -- while `S * U ≤ 128 * T^24 * m << m^2 / (128 * T^4)`!
  -- Even simpler: `S * U ≤ β`! Let's check: `2 * (S * U) + 2 * capacity ≤ 2 * β + actual ≤ 4 * β + actual ≤ R`!
  have hSU_le_beta : S m * U m i ≤ β m i := by
    have hU_le : (U m i : ℝ) ≤ m := by exact_mod_cast (show U m i ≤ m by have := hr.chain_cost; omega)
    have hS_le : (S m : ℝ) ≤ 128 * T m ^ 24 := by
      rw [S_cast]
      have hsb := (size_bounds hw.2.1).2
      have h24 : (level m : ℝ) ^ 24 ≤ T m ^ 24 := pow_le_pow_left₀ (lt_of_lt_of_le one_pos hw.2.1).le hw.2.2.2.1 24
      linarith
    have hq_le : (q m : ℝ) ≤ 2 * T m ^ 4 := by
      rw [q_cast]
      have hgb := (grid_bounds hw.2.1).2
      have h4 : (level m : ℝ) ^ 4 ≤ T m ^ 4 := pow_le_pow_left₀ (lt_of_lt_of_le one_pos hw.2.1).le hw.2.2.2.1 4
      linarith
    have hcap_lo : (m : ℝ) ^ 2 / 64 ≤ (capacity m i : ℝ) := hcaplo i hi
    have hp : (0 : ℝ) < m := by exact_mod_cast hr.positive
    have hT28 : 16384 * T m ^ 28 < (m : ℝ) := by
      have := (div_lt_iff₀ hp).mp hneg28
      linarith
    have hT_pos : (0 : ℝ) < T m := by linarith
    have hSUq_le : (S m : ℝ) * (U m i : ℝ) * (q m : ℝ) ≤ (β m i : ℝ) * (q m : ℝ) := by
      have h1 : (S m : ℝ) * (U m i : ℝ) ≤ (128 * T m ^ 24) * (m : ℝ) :=
        mul_le_mul hS_le hU_le (by positivity) (by positivity)
      have h2 : (S m : ℝ) * (U m i : ℝ) * (q m : ℝ) ≤ ((128 * T m ^ 24) * (m : ℝ)) * (2 * T m ^ 4) :=
        mul_le_mul h1 hq_le (by positivity) (by positivity)
      have h3 : ((128 * T m ^ 24) * (m : ℝ)) * (2 * T m ^ 4) = 256 * T m ^ 28 * (m : ℝ) := by ring
      have h4 : 256 * T m ^ 28 * (m : ℝ) ≤ (m : ℝ) ^ 2 / 64 := by
        have hmul : (16384 * T m ^ 28) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hT28.le hp.le
        linarith [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring]
      have hbm : (β m i : ℝ) * (q m : ℝ) = (capacity m i : ℝ) := by exact_mod_cast hr.beta_mul
      linarith
    have hq_pos_r : (0 : ℝ) < q m := by exact_mod_cast q_pos m
    have hSU_r : (S m : ℝ) * (U m i : ℝ) ≤ (β m i : ℝ) :=
      le_of_mul_le_mul_right hSUq_le hq_pos_r
    exact_mod_cast hSU_r
  have h512_le : 512 * M₀ m i ≤ R m i := by
    -- Actually 512 * M₀ ≤ capacity since depth - 6 ≥ tail + 2 ≥ 10 so 2^(depth - 6) ≥ 1024!
    have hd16 : 16 ≤ depth m := by
      -- tail ≥ 10 since T ≥ 4096 -> level ≥ 2048 -> log2(level^4) ≥ 44!
      have hlev : (2048 : ℝ) ≤ level m := by linarith [hw.2.2.1]
      have hlog : (11 : ℝ) ≤ Real.logb 2 (level m) := by
        have h1 : (2 : ℝ) ^ (11 : ℕ) ≤ level m := by norm_num; linarith
        have h2 : Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) ≤ Real.logb 2 (level m) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
        exact h2
      have htail10 : 10 ≤ tail m := by
        have h44 : (44 : ℝ) ≤ Real.logb 2 (level m ^ 4) := by
          rw [Real.logb_pow]; push_cast; linarith
        have hceil : (44 : ℝ) ≤ (tail m : ℝ) := h44.trans (Nat.le_ceil _)
        have : 44 ≤ tail m := by exact_mod_cast hceil
        omega
      have := hr.depth_lower
      omega
    have hpow512 : 512 ≤ 2 ^ (depth m - 6) := by
      calc 512 = 2 ^ 9 := by decide
        _ ≤ 2 ^ (depth m - 6) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcap1 : 1 ≤ (table i).cap := (profile_bounds i).1
    have h512c : 512 * M₀ m i ≤ capacity m i := by
      unfold capacity
      calc 512 * M₀ m i ≤ 2 ^ (depth m - 6) * M₀ m i := Nat.mul_le_mul_right _ hpow512
        _ = M₀ m i * 2 ^ (depth m - 6) := mul_comm _ _
        _ ≤ (table i).cap * M₀ m i * 2 ^ (depth m - 6) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hcap1)
    omega
  refine ⟨hr, hc2, hact_pos, hfit, hdisj, hjge, hjle i hi, hbud i hi,
    hactual_cap1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hR_lt_2m2.trans hpow2, by omega, huJ, hfirst.1, by simpa [eAt, stepWidth, bCap] using hfirst.2,
    h512_le, ?_⟩
  unfold free A
  rw [Nat.mul_right_comm]
  exact Nat.le_mul_of_pos_right _ hr.starting.1

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
