import SegmentTransfer.Asymptotics

/-!
# Placement Geometry, Jump Bounds, Paired-Product Caps, and Overhead Budget (`OverheadBounds`)

Proves the exact integer placement geometry for `SEGMENT-TRANSFER`:
1. `localStart`, `zStart`, and `jumpGamma` derived from `Packing.runPack`, with divisibility
   by `repeats m i`, disjointness of all placed intervals, and fit inside `rowLength m i`.
2. Two-sided jump bounds `chunkPieceW m i c step.succ ≤ jumpGamma m i c step ≤ bCap m i (s - 1)`.
3. Paired-product degree caps (`A_g = min P (R/2 - L_g)`, `Q_g = P - A_g`).
4. Asymptotic overhead budget `U m i + A m i + overheadBound m i ≤ m` eventually.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.SecondTerm
open Filter
open scoped Topology

noncomputable section

/-! ## Section 1: Exact Piece Starts, Disjointness, and Divisibility -/

/-- The completed packing state for budget `m` and profile `i`. -/
def packState (m : ℕ) (i : Fin 8) : PackState (rows m) (S m) :=
  runPack (G := rows m) (k := tail m) (S m) (pow_pos (q_pos m) 3)
    (rowLength m i) (chunkPieceW m i) (segRowMap m i)

/-- Destination row of piece `(c, step)`. -/
def rowOf (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) : Fin (rows m) :=
  segRowMap m i step ((packState m i).assigned c.val)

/-- Strict total order on `(Fin (tail m + 1) × Fin (S m))`: decreasing `step`, then increasing `c`. -/
def pieceLt (m : ℕ) (p q : Fin (tail m + 1) × Fin (S m)) : Prop :=
  q.1.val < p.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val)

instance (m : ℕ) : DecidableRel (pieceLt m) := fun p q => by
  unfold pieceLt; infer_instance

lemma pieceLt_trans {m : ℕ} {a b c : Fin (tail m + 1) × Fin (S m)}
    (hab : pieceLt m a b) (hbc : pieceLt m b c) : pieceLt m a c := by
  unfold pieceLt at *; omega

lemma pieceLt_irrefl {m : ℕ} (a : Fin (tail m + 1) × Fin (S m)) : ¬ pieceLt m a a := by
  unfold pieceLt; omega

lemma pieceLt_trichotomy {m : ℕ} (a b : Fin (tail m + 1) × Fin (S m)) :
    pieceLt m a b ∨ a = b ∨ pieceLt m b a := by
  rcases lt_trichotomy b.1.val a.1.val with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.2.val b.2.val with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext (Fin.ext h1.symm) (Fin.ext h2)))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Local start offset `p_{step, c}` of piece `(c, step)` inside its row cell. -/
def localStart (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
      (fun p => rowOf m i p.2 p.1 = rowOf m i c step ∧ pieceLt m p (step, c)),
    chunkPieceW m i p.2.val p.1

/-- Global start offset `z_{step, c, l}` of piece `(c, step)` in copy `l`. -/
def zStart (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) (l : ℕ) : ℕ :=
  free m i + H m i * (rowOf m i c step).val + l * rowLength m i + localStart m i c step

/-- Jump distance `γ_{s, c} = z_{s-1, c, 0} - z_{s, c, 0}` for `step : Fin (tail m)`. -/
def jumpGamma (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m)) : ℕ :=
  zStart m i c step.castSucc 0 - zStart m i c step.succ 0

lemma repeats_dvd_localStart (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) :
    repeats m i ∣ localStart m i c step :=
  Finset.dvd_sum fun p _ => repeats_dvd_chunkPieceW m i p.2.val p.1

lemma repeats_dvd_free (m : ℕ) (i : Fin 8) : repeats m i ∣ free m i :=
  dvd_mul_of_dvd_left (repeats_dvd_A m i) _

lemma repeats_dvd_H (m : ℕ) (i : Fin 8) : repeats m i ∣ H m i :=
  dvd_mul_right _ _

lemma repeats_dvd_zStart (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m + 1)) (l : ℕ) :
    repeats m i ∣ zStart m i c step l := by
  unfold zStart
  exact dvd_add (dvd_add (dvd_add (repeats_dvd_free m i)
    (dvd_mul_of_dvd_left (repeats_dvd_H m i) _))
    (dvd_mul_of_dvd_right (repeats_dvd_rowLength m i) _))
    (repeats_dvd_localStart m i c step)

lemma repeats_dvd_jumpGamma (m : ℕ) (i : Fin 8) (c : Fin (S m)) (step : Fin (tail m)) :
    repeats m i ∣ jumpGamma m i c step :=
  Nat.dvd_sub (repeats_dvd_zStart m i c step.castSucc 0) (repeats_dvd_zStart m i c step.succ 0)

/-- Sum of `chunkPieceW` over all pieces placed in row `y` equals `(packState m i).load y`. -/
lemma sum_row_eq_load (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i) (y : Fin (rows m)) :
    (∑ p ∈ (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
        (fun p => rowOf m i p.2 p.1 = y), chunkPieceW m i p.2.val p.1) =
      (packState m i).load y := by
  have hcomp := segment_pack_complete m i h hcap2 hlong hact_pos
  change (packState m i).nextChunk = S m ∧ LoadInv (chunkPieceW m i) (segRowMap m i) (packState m i) ∧
    ∀ r, (packState m i).load r ≤ rowLength m i at hcomp
  rw [hcomp.2.1.2 y, hcomp.1]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun step _ => ?_
  rfl

/-- Every piece `(c, step)` fits within `rowLength m i`: `localStart + chunkPieceW ≤ rowLength`. -/
theorem localStart_add_width_le_rowLength (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i) (c : Fin (S m)) (step : Fin (tail m + 1)) :
    localStart m i c step + chunkPieceW m i c.val step ≤ rowLength m i := by
  have hcomp := segment_pack_complete m i h hcap2 hlong hact_pos
  set y := rowOf m i c step
  set S_lt := (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
    (fun p => rowOf m i p.2 p.1 = y ∧ pieceLt m p (step, c))
  set S_all := (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
    (fun p => rowOf m i p.2 p.1 = y)
  have hnotmem : (step, c) ∉ S_lt := by
    simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _; exact pieceLt_irrefl (step, c)
  have hsub : insert (step, c) S_lt ⊆ S_all := by
    intro p hp
    simp only [Finset.mem_insert, S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with rfl | hp
    · rfl
    · exact hp.1
  calc
    localStart m i c step + chunkPieceW m i c.val step
        = ∑ p ∈ insert (step, c) S_lt, chunkPieceW m i p.2.val p.1 := by
          rw [Finset.sum_insert hnotmem, add_comm]; rfl
    _ ≤ ∑ p ∈ S_all, chunkPieceW m i p.2.val p.1 :=
          Finset.sum_le_sum_of_subset hsub
    _ = (packState m i).load y := sum_row_eq_load m i h hcap2 hlong hact_pos y
    _ ≤ rowLength m i := hcomp.2.2 y

/-- If `(step₁, c₁)` strictly precedes `(step₂, c₂)` in the same row, their local intervals do not overlap. -/
lemma localStart_add_width_le_of_lt (m : ℕ) (i : Fin 8)
    (c₁ c₂ : Fin (S m)) (step₁ step₂ : Fin (tail m + 1))
    (hrow : rowOf m i c₁ step₁ = rowOf m i c₂ step₂)
    (hlt : pieceLt m (step₁, c₁) (step₂, c₂)) :
    localStart m i c₁ step₁ + chunkPieceW m i c₁.val step₁ ≤ localStart m i c₂ step₂ := by
  set y := rowOf m i c₂ step₂
  set S₁ := (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
    (fun p => rowOf m i p.2 p.1 = rowOf m i c₁ step₁ ∧ pieceLt m p (step₁, c₁))
  set S₂ := (Finset.univ : Finset (Fin (tail m + 1) × Fin (S m))).filter
    (fun p => rowOf m i p.2 p.1 = y ∧ pieceLt m p (step₂, c₂))
  have hnotmem : (step₁, c₁) ∉ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact pieceLt_irrefl (step₁, c₁) h
  have hsub : insert (step₁, c₁) S₁ ⊆ S₂ := by
    intro p hp
    simp only [Finset.mem_insert, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with rfl | hp
    · exact ⟨hrow, hlt⟩
    · exact ⟨hp.1.trans hrow, pieceLt_trans hp.2 hlt⟩
  calc
    localStart m i c₁ step₁ + chunkPieceW m i c₁.val step₁
        = ∑ p ∈ insert (step₁, c₁) S₁, chunkPieceW m i p.2.val p.1 := by
          rw [Finset.sum_insert hnotmem, add_comm]; rfl
    _ ≤ ∑ p ∈ S₂, chunkPieceW m i p.2.val p.1 :=
          Finset.sum_le_sum_of_subset hsub

/-- All placed intervals `[zStart c step l, zStart c step l + w)` for `l < repeats m i`
lie inside `[free m i, free m i + rows m * H m i)` and are pairwise disjoint! -/
theorem zStart_disjoint (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i)
    (c₁ c₂ : Fin (S m)) (step₁ step₂ : Fin (tail m + 1)) (l₁ l₂ : Fin (repeats m i))
    (hne : (c₁, step₁, l₁) ≠ (c₂, step₂, l₂)) :
    zStart m i c₁ step₁ l₁.val + chunkPieceW m i c₁.val step₁ ≤ zStart m i c₂ step₂ l₂.val ∨
    zStart m i c₂ step₂ l₂.val + chunkPieceW m i c₂.val step₂ ≤ zStart m i c₁ step₁ l₁.val := by
  have hfit1 := localStart_add_width_le_rowLength m i h hcap2 hlong hact_pos c₁ step₁
  have hfit2 := localStart_add_width_le_rowLength m i h hcap2 hlong hact_pos c₂ step₂
  rcases lt_trichotomy (rowOf m i c₁ step₁).val (rowOf m i c₂ step₂).val with hr | hr | hr
  · left
    unfold zStart H
    have hl1 : l₁.val + 1 ≤ repeats m i := l₁.isLt
    have hmul : (l₁.val + 1) * rowLength m i ≤ repeats m i * rowLength m i :=
      Nat.mul_le_mul_right _ hl1
    have hrow : (rowOf m i c₁ step₁).val + 1 ≤ (rowOf m i c₂ step₂).val := hr
    have hH : ((rowOf m i c₁ step₁).val + 1) * (repeats m i * rowLength m i) ≤
        (rowOf m i c₂ step₂).val * (repeats m i * rowLength m i) :=
      Nat.mul_le_mul_right _ hrow
    nlinarith
  · have hrow_eq : rowOf m i c₁ step₁ = rowOf m i c₂ step₂ := Fin.ext hr
    rcases lt_trichotomy l₁.val l₂.val with hl | hl | hl
    · left
      unfold zStart
      rw [hrow_eq]
      have hmul : (l₁.val + 1) * rowLength m i ≤ l₂.val * rowLength m i :=
        Nat.mul_le_mul_right _ hl
      nlinarith
    · have hl_eq : l₁ = l₂ := Fin.ext hl
      rcases pieceLt_trichotomy (step₁, c₁) (step₂, c₂) with hp | hp | hp
      · left
        unfold zStart
        rw [hrow_eq, hl_eq]
        have := localStart_add_width_le_of_lt m i c₁ c₂ step₁ step₂ hrow_eq hp
        omega
      · exfalso
        apply hne
        have hstep : step₁ = step₂ := congrArg Prod.fst hp
        have hc : c₁ = c₂ := congrArg Prod.snd hp
        simp [hc, hstep, hl_eq]
      · right
        unfold zStart
        rw [hrow_eq, hl_eq]
        have := localStart_add_width_le_of_lt m i c₂ c₁ step₂ step₁ hrow_eq.symm hp
        omega
    · right
      unfold zStart
      rw [hrow_eq]
      have hmul : (l₂.val + 1) * rowLength m i ≤ l₁.val * rowLength m i :=
        Nat.mul_le_mul_right _ hl
      nlinarith
  · right
    unfold zStart H
    have hl2 : l₂.val + 1 ≤ repeats m i := l₂.isLt
    have hmul : (l₂.val + 1) * rowLength m i ≤ repeats m i * rowLength m i :=
      Nat.mul_le_mul_right _ hl2
    have hrow : (rowOf m i c₂ step₂).val + 1 ≤ (rowOf m i c₁ step₁).val := hr
    have hH : ((rowOf m i c₂ step₂).val + 1) * (repeats m i * rowLength m i) ≤
        (rowOf m i c₁ step₁).val * (repeats m i * rowLength m i) :=
      Nat.mul_le_mul_right _ hrow
    nlinarith

/-! ## Section 2: Unified `destRow` Formula and Two-Sided Jump Bounds -/

lemma destRow_eq_div (m : ℕ) (i : Fin 8) (h : Room m i) (hact_pos : 0 < actual m i)
    (y : ℕ) (step : Fin (tail m + 1)) :
    destRow m i y step =
      (y * (q m * actual m i - (q m - 1) * (bCap m i (depth m - tail m + step.val) - β m i))) /
        (q m * actual m i) := by
  unfold destRow
  split_ifs with h0
  · rw [h0, Nat.add_zero, bCap_s0 m i h, Nat.sub_self, Nat.mul_zero, Nat.sub_zero]
    rw [Nat.mul_div_cancel y (Nat.mul_pos (q_pos m) hact_pos)]
  · rfl

lemma bCap_mono (m : ℕ) (i : Fin 8) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    bCap m i s₁ ≤ bCap m i s₂ := by
  unfold bCap
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hs 6))

lemma bCap_succ_eq_two_mul (m : ℕ) (i : Fin 8) {s : ℕ} (hs : 6 ≤ s) :
    bCap m i (s + 1) = 2 * bCap m i s := by
  unfold bCap
  have he : s + 1 - 6 = (s - 6) + 1 := by omega
  rw [he, pow_succ]
  ring

lemma rowOf_antitone (m : ℕ) (i : Fin 8) (h : Room m i) (hact_pos : 0 < actual m i)
    (c : Fin (S m)) (step : Fin (tail m)) :
    (rowOf m i c step.succ).val ≤ (rowOf m i c step.castSucc).val := by
  simp only [rowOf, segRowMap]
  rw [destRow_eq_div m i h hact_pos, destRow_eq_div m i h hact_pos]
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_left
  apply Nat.mul_le_mul_left
  apply Nat.sub_le_sub_right
  exact bCap_mono m i (by simp)

/-- Lower bound on `jumpGamma`: `chunkPieceW m i c.val step.succ ≤ jumpGamma m i c step`. -/
theorem stepWidth_le_jumpGamma (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i)
    (c : Fin (S m)) (step : Fin (tail m)) :
    chunkPieceW m i c.val step.succ ≤ jumpGamma m i c step := by
  have hanti := rowOf_antitone m i h hact_pos c step
  have hfit := localStart_add_width_le_rowLength m i h hcap2 hlong hact_pos c step.succ
  rcases Nat.eq_or_lt_of_le hanti with heq | hlt
  · have hrow : rowOf m i c step.succ = rowOf m i c step.castSucc := Fin.ext heq
    have hlt_p : pieceLt m (step.succ, c) (step.castSucc, c) := Or.inl (by simp)
    have hloc := localStart_add_width_le_of_lt m i c c step.succ step.castSucc hrow hlt_p
    unfold jumpGamma zStart
    rw [hrow]
    omega
  · unfold jumpGamma zStart H
    have hr1 : 1 ≤ repeats m i := h.starting.1
    have hrow : (rowOf m i c step.succ).val + 1 ≤ (rowOf m i c step.castSucc).val := hlt
    have hH : ((rowOf m i c step.succ).val + 1) * (repeats m i * rowLength m i) ≤
        (rowOf m i c step.castSucc).val * (repeats m i * rowLength m i) :=
      Nat.mul_le_mul_right _ hrow
    have hrl : rowLength m i ≤ repeats m i * rowLength m i := by
      simpa using Nat.mul_le_mul_right (rowLength m i) hr1
    have hH' : repeats m i * rowLength m i * (rowOf m i c step.succ).val + repeats m i * rowLength m i ≤
        repeats m i * rowLength m i * (rowOf m i c step.castSucc).val := by nlinarith
    omega

/-- Sharp `q^2`-weighted row error bound: `rows * repeats * (W + repeats) * q^2 ≤ 4 * m^2`. -/
lemma row_error_q2 (m : ℕ) (i : Fin 8) (h : Room m i) :
    rows m * repeats m i * (W m i + repeats m i) * q m ^ 2 ≤ 4 * m ^ 2 := by
  have hW := h.W_width
  have hA : A m i ≤ m := by have := h.chain_cost; omega
  have h1 : rows m * repeats m i * (W m i + repeats m i) * q m ^ 2 ≤
      rows m * repeats m i * (8 * (q m * m)) * q m ^ 2 := by
    have := Nat.mul_le_mul_left (rows m * repeats m i) hW
    exact Nat.mul_le_mul_right (q m ^ 2) this
  have h2 : rows m * repeats m i * (8 * (q m * m)) * q m ^ 2 =
      (2 * q m ^ 6 * repeats m i) * (4 * m) := by
    unfold rows; ring
  have h3 : 2 * q m ^ 6 * repeats m i = A m i := by
    unfold A S q; ring
  rw [h2, h3] at h1
  nlinarith

set_option maxHeartbeats 800000 in
/-- Upper bound on `jumpGamma`: eventually `jumpGamma m i c step ≤ bCap m i (depth m - tail m + step.val)`. -/
theorem jumpGamma_le_bCap_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
      ∀ (c : Fin (S m)) (step : Fin (tail m)),
        jumpGamma m i c step ≤ bCap m i (depth m - tail m + step.val) := by
  filter_upwards [room_eventually, two_mul_cap_le_actual, spill_minLong_eventually,
    H_mul_q_le_beta_eventually, capacity_lower_eventually,
    T_atTop.eventually_ge_atTop 2048] with m hroom hcap2 hlong hHq hcaplo hT
  intro i hi c step
  have hr := hroom i hi
  obtain ⟨hc2, hact_pos⟩ := hcap2 i hi
  have hl := hlong i hi
  obtain ⟨h16, hbeta_pos⟩ := hHq i hi
  have hq_pos : 0 < q m := q_pos m
  have hq_ge : 2048 ≤ q m := by
    have h1 : (2048 : ℝ) ≤ q m := by rw [q_cast]; linarith [hr.grid_large]
    exact_mod_cast h1
  have hdl := hr.depth_lower
  set s := depth m - tail m + step.val
  have hs6 : 6 ≤ s := by omega
  have hbeta_le_b : β m i ≤ bCap m i s := by
    rw [← bCap_s0 m i hr]
    exact bCap_mono m i (Nat.le_add_right _ _)
  have hb_next : bCap m i (s + 1) = 2 * bCap m i s := bCap_succ_eq_two_mul m i hs6
  have hb_next_le : bCap m i (s + 1) ≤ capacity m i := by
    unfold bCap capacity
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  -- Step 1: bound jumpGamma ≤ H * (y_prev - y_next) + H
  have hfit_prev := localStart_add_width_le_rowLength m i hr hc2 hl hact_pos c step.castSucc
  have hrl_le_H : rowLength m i ≤ H m i := by
    unfold H; simpa using Nat.mul_le_mul_right (rowLength m i) hr.starting.1
  have hj_le : jumpGamma m i c step ≤
      H m i * ((rowOf m i c step.castSucc).val - (rowOf m i c step.succ).val) + H m i := by
    have hanti := rowOf_antitone m i hr hact_pos c step
    unfold jumpGamma zStart
    rw [Nat.mul_sub]
    omega
  -- Step 2: bound (y_prev - y_next) * (q * actual) ≤ rows * (q - 1) * bCap s + q * actual
  set D := q m * actual m i
  have hD_pos : 0 < D := Nat.mul_pos hq_pos hact_pos
  set y := ((packState m i).assigned c.val).val
  have hy_lt : y < rows m := ((packState m i).assigned c.val).isLt
  set num1 := D - (q m - 1) * (bCap m i s - β m i)
  set num2 := D - (q m - 1) * (bCap m i (s + 1) - β m i)
  have hnum_le1 : (q m - 1) * (bCap m i s - β m i) ≤ D := by
    have : bCap m i s - β m i ≤ actual m i := by omega
    have h1 := Nat.mul_le_mul_left (q m - 1) this
    have h2 := Nat.mul_le_mul_right (actual m i) (Nat.sub_le (q m) 1)
    omega
  have hnum_le2 : (q m - 1) * (bCap m i (s + 1) - β m i) ≤ D := by
    have : bCap m i (s + 1) - β m i ≤ actual m i := by omega
    have h1 := Nat.mul_le_mul_left (q m - 1) this
    have h2 := Nat.mul_le_mul_right (actual m i) (Nat.sub_le (q m) 1)
    omega
  have hdiff_num : num1 - num2 = (q m - 1) * bCap m i s := by
    have h1 : num1 - num2 = (q m - 1) * (bCap m i (s + 1) - β m i) - (q m - 1) * (bCap m i s - β m i) := by
      dsimp only [num1, num2]; omega
    rw [h1, ← Nat.mul_sub]
    congr 1; omega
  have hy1 : (rowOf m i c step.castSucc).val = (y * num1) / D := by
    simp only [rowOf, segRowMap]
    exact destRow_eq_div m i hr hact_pos y step.castSucc
  have hy2 : (rowOf m i c step.succ).val = (y * num2) / D := by
    simp only [rowOf, segRowMap]
    exact destRow_eq_div m i hr hact_pos y step.succ
  have hdy : ((rowOf m i c step.castSucc).val - (rowOf m i c step.succ).val) * D ≤
      rows m * ((q m - 1) * bCap m i s) + D := by
    rw [hy1, hy2]
    have h1 : (y * num1) / D * D ≤ y * num1 := Nat.div_mul_le_self _ _
    have h2 : y * num2 < ((y * num2) / D + 1) * D := (Nat.lt_mul_div_succ _ hD_pos).trans_eq (mul_comm _ _)
    have hnum_ge : num2 ≤ num1 := by
      dsimp only [num1, num2]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (by omega) _)) _
    have hy_diff : y * num1 - y * num2 = y * (num1 - num2) := (Nat.mul_sub y num1 num2).symm
    have hmul_le : y * (num1 - num2) ≤ rows m * (num1 - num2) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hy_lt)
    rw [hdiff_num] at hmul_le
    have h2' : y * num2 < y * num2 / D * D + D := by linarith
    have hsub_eq : y * num1 - y * num2 = y * ((q m - 1) * bCap m i s) := by
      rw [hy_diff, hdiff_num]
    have hle12 : y * num2 ≤ y * num1 := Nat.mul_le_mul_left y hnum_ge
    rw [Nat.sub_mul]
    omega
  -- Step 3: multiply by H and combine with rows * H ≤ actual + 4 * m^2 / q^2 and m^2 ≤ 32 * actual
  have hact_ge_m2 : m ^ 2 ≤ 32 * actual m i := by
    have h1 : (m : ℝ) ^ 2 ≤ 64 * (capacity m i : ℝ) := by linarith [hcaplo i hi]
    have h2 : m ^ 2 ≤ 64 * capacity m i := by exact_mod_cast h1
    omega
  have hrowH_err : (rows m * H m i - actual m i) * q m ^ 2 ≤ 128 * actual m i := by
    have h1 := hr.row_size.2
    have h2 := row_error_q2 m i hr
    have h3 : rows m * H m i - actual m i ≤ rows m * repeats m i * (W m i + repeats m i) := by omega
    have h4 := Nat.mul_le_mul_right (q m ^ 2) h3
    omega
  have hrowH_mul : rows m * H m i * (q m - 1) * q m ≤ actual m i * (q m - 1) * q m + 128 * actual m i := by
    have h1 : rows m * H m i = actual m i + (rows m * H m i - actual m i) :=
      (Nat.add_sub_of_le hr.row_size.1).symm
    have h2 : (rows m * H m i - actual m i) * (q m - 1) * q m ≤
        (rows m * H m i - actual m i) * q m ^ 2 := by
      have : (q m - 1) * q m ≤ q m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      nlinarith
    calc
      rows m * H m i * (q m - 1) * q m
          = actual m i * (q m - 1) * q m + (rows m * H m i - actual m i) * (q m - 1) * q m := by
            conv_lhs => rw [h1]; ring
      _ ≤ actual m i * (q m - 1) * q m + (rows m * H m i - actual m i) * q m ^ 2 :=
            Nat.add_le_add_left h2 _
      _ ≤ actual m i * (q m - 1) * q m + 128 * actual m i :=
            Nat.add_le_add_left hrowH_err _
  -- Now prove jumpGamma * (D * q) ≤ bCap s * (D * q)
  have hDq_pos : 0 < D * q m := Nat.mul_pos hD_pos hq_pos
  apply Nat.le_of_mul_le_mul_right _ hDq_pos
  have hstep_a : jumpGamma m i c step * D ≤
      rows m * H m i * ((q m - 1) * bCap m i s) + 2 * H m i * D := by
    have hmul := Nat.mul_le_mul_left (H m i) hdy
    have hjmul := Nat.mul_le_mul_right D hj_le
    nlinarith
  have hstep_b : jumpGamma m i c step * (D * q m) ≤
      (rows m * H m i * (q m - 1) * q m) * bCap m i s + 2 * (q m * H m i) * D := by
    have := Nat.mul_le_mul_right (q m) hstep_a
    nlinarith
  have h2qH : 2 * (q m * H m i) ≤ bCap m i s := by
    have : 16 * q m * H m i ≤ bCap m i s := h16.trans hbeta_le_b
    linarith [show 16 * q m * H m i = 16 * (q m * H m i) by ring]
  -- Check: (actual * (q - 1) * q + 128 * actual) * b + (q * actual) * b ≤ (q * actual * q) * b
  -- i.e. (q^2 - q + 128 + q) * actual * b = (q^2 + 128) * actual * b ... wait!
  -- Look at 2 * q * H * D: D = q * actual, so 2 * (q * H) * (q * actual) ≤ (b / 8) * (q * actual)!
  -- Because 16 * q * H ≤ b => 2 * q * H * 8 ≤ b!
  have h8 : 8 * (2 * (q m * H m i)) ≤ bCap m i s := by
    have : 16 * q m * H m i ≤ bCap m i s := h16.trans hbeta_le_b
    linarith [show 16 * q m * H m i = 16 * (q m * H m i) by ring]
  have hfin : 8 * (jumpGamma m i c step * (D * q m)) ≤ 8 * (bCap m i s * (D * q m)) := by
    have h1 := Nat.mul_le_mul_left 8 hstep_b
    have h2 := Nat.mul_le_mul_right (bCap m i s) hrowH_mul
    have h3 : 8 * (2 * (q m * H m i) * D) ≤ bCap m i s * D := by
      have := Nat.mul_le_mul_right D h8
      linarith
    -- 8 * (actual * (q - 1) * q + 128 * actual) * b + b * (q * actual)
    -- = (8*q^2 - 8*q + 1024 + q) * actual * b = (8*q^2 - 7*q + 1024) * actual * b
    -- ≤ 8*q^2 * actual * b since 1024 ≤ 7 * 2048 ≤ 7 * q!
    have hq_simp : (q m - 1) * q m + q m = q m * q m := by
      have : (q m - 1) + 1 = q m := Nat.sub_add_cancel hq_pos
      calc
        (q m - 1) * q m + q m = ((q m - 1) + 1) * q m := by ring
        _ = q m * q m := by rw [this]
    have h7q : 1024 ≤ 7 * q m := by omega
    have hkey : 8 * (actual m i * (q m - 1) * q m + 128 * actual m i) + D ≤ 8 * (D * q m) := by
      dsimp only [D]
      have ha1 : actual m i * (q m - 1) * q m + actual m i * q m = actual m i * (q m * q m) := by
        calc
          actual m i * (q m - 1) * q m + actual m i * q m
              = actual m i * ((q m - 1) * q m + q m) := by ring
          _ = actual m i * (q m * q m) := by rw [hq_simp]
      have ha2 : 1024 * actual m i ≤ 7 * (actual m i * q m) := by
        have := Nat.mul_le_mul_left (actual m i) h7q
        linarith
      linarith [show 8 * (q m * actual m i * q m) = 8 * (actual m i * (q m * q m)) by ring]
    have hkey_b := Nat.mul_le_mul_right (bCap m i s) hkey
    linarith [show 8 * (jumpGamma m i c step * (D * q m)) ≤
      8 * ((rows m * H m i * (q m - 1) * q m) * bCap m i s) + 8 * (2 * (q m * H m i) * D) by linarith,
      show 8 * ((rows m * H m i * (q m - 1) * q m) * bCap m i s) ≤
      8 * ((actual m i * (q m - 1) * q m + 128 * actual m i) * bCap m i s) by linarith]
  omega

/-! ## Section 3: Paired-Product Degree Caps -/

/-- Exact degree caps for the paired-product trick `A = min P (R/2 - L_g)`, `Q = P - A`. -/
theorem paired_product_caps {R P L_g H_g b_r : ℕ}
    (h1 : P + H_g + b_r < R) (h2 : 2 * b_r + H_g < R) (hLH : L_g ≤ H_g)
    (h2L : 2 * L_g ≤ R) (hLb : L_g + b_r ≤ R / 2) :
    let A_g := min P (R / 2 - L_g)
    let Q_g := P - A_g
    ∀ p p' : ℕ, p ≤ L_g → p' ≤ L_g →
      2 * A_g + p + p' ≤ R ∧
      A_g + p + b_r ≤ R ∧
      Q_g + H_g + 2 * b_r ≤ R ∧
      Q_g + H_g + A_g + b_r ≤ R := by
  intro A_g Q_g p p' hp hp'
  have hA_le_P : A_g ≤ P := min_le_left _ _
  have hA_le_half : A_g ≤ R / 2 - L_g := min_le_right _ _
  have hQA : Q_g + A_g = P := Nat.sub_add_cancel hA_le_P
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · by_cases hcase : P ≤ R / 2 - L_g
    · have hAeq : A_g = P := min_eq_left hcase
      have hQ0 : Q_g = 0 := by omega
      omega
    · have hAeq : A_g = R / 2 - L_g := min_eq_right (by omega)
      omega
  · omega

/-! ## Section 4: Asymptotic Overhead Gate Budget -/

/-- Generous upper bound on all overhead gates beyond `U m i + A m i`:
binary powering, fixed shifts, diagonal corrections, grouped Horner, base subtraction,
cell gaps, and top block. -/
def overheadBound (m : ℕ) (i : Fin 8) : ℕ :=
  64 * (S m * (tail m + 4) * (depth m + 64) +
        W m i / repeats m i +
        rows m * repeats m i * (depth m + 64) +
        up (4 * β m i) (A₀ m i) +
        (rows m * repeats m i * (W m i + repeats m i)) / A₀ m i +
        depth m + 256)

set_option maxHeartbeats 800000 in
/-- Eventually `U m i + A m i + overheadBound m i ≤ m` for all active profiles `i`. -/
theorem overhead_within_budget :
    ∀ᶠ m : ℕ in atTop, ∀ i, active m i →
      U m i + A m i + overheadBound m i ≤ m := by
  filter_upwards [base_large, budget_window, unit_bounds, cost_window, layer_window,
    room_eventually, T_atTop.eventually_ge_atTop 10000000000000000,
    rootLevel_atTop.eventually_ge_atTop 4,
    (negligible_power 32).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num))]
      with m hm hw hu hc hlay hroom hT hrl hneg
  intro i hi
  have hr := hroom i hi
  have hd6 : 6 ≤ depth m := by have := hlay.1; omega
  have hp : (0 : ℝ) < m := by exact_mod_cast hr.positive
  have hT256 : (256 : ℝ) ≤ T m := by linarith
  have hT_pos : (0 : ℝ) < T m := by linarith
  have hlev_pos : (0 : ℝ) < level m := lt_of_lt_of_le one_pos hw.2.1
  have hlev_le_T : (level m : ℝ) ≤ T m := hw.2.2.2.1
  have hT_le_2lev : T m ≤ 2 * (level m : ℝ) := hw.2.2.1
  have hrl_pos : (0 : ℝ) < rootLevel m := by positivity
  have hrl_le_sqrt : (rootLevel m : ℝ) ≤ Real.sqrt (T m) := by
    unfold rootLevel
    exact (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hlev_le_T)
  -- Key lower bound on levelCost m: m / (T m)^2.5 ≤ levelCost m, so levelCost m ≥ m / T^3 * √T
  -- Actually even simpler: rootLevel m ≤ √T and level m ≤ T, so rootLevel m * level m^2 ≤ T^2 * √T
  -- And we have T^32 / m < 1 / 10^6, so T^29 < m / (10^6 * T^3) ≤ levelCost m / 10^6!
  have hlc_ge : (m : ℝ) / (T m ^ 2 * Real.sqrt (T m)) ≤ levelCost m := by
    unfold levelCost
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    have hsq : (level m : ℝ) ^ 2 ≤ T m ^ 2 := pow_le_pow_left₀ hlev_pos.le hlev_le_T 2
    rw [mul_comm (T m ^ 2) (Real.sqrt (T m))]
    exact mul_le_mul hrl_le_sqrt hsq (by positivity) (by positivity)
  have hsqrt_le : Real.sqrt (T m) ≤ T m := by
    have h1 : (1 : ℝ) ≤ T m := by linarith
    calc Real.sqrt (T m) ≤ Real.sqrt (T m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T m := Real.sqrt_sq hT_pos.le
  have hlc_ge_T3 : (m : ℝ) / T m ^ 3 ≤ levelCost m := by
    refine le_trans ?_ hlc_ge
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    nlinarith [sq_nonneg (T m)]
  -- Also U + A = width * units ≤ m - levelCost m
  have hUA_cast : ((U m i + A m i : ℕ) : ℝ) = width m i * units m i := by
    rw [Nat.cast_add, U_cast i hd6, A_cast, chainBudget]
    ring
  have hUA_le : ((U m i + A m i : ℕ) : ℝ) + levelCost m ≤ m := by
    rw [hUA_cast]; linarith [(hc i hi).1]
  -- So it suffices to prove (overheadBound m i : ℝ) ≤ levelCost m!
  suffices hov : (overheadBound m i : ℝ) ≤ levelCost m by
    have hreal : ((U m i + A m i + overheadBound m i : ℕ) : ℝ) ≤ m := by
      push_cast at hUA_le ⊢; linarith
    exact_mod_cast hreal
  -- Bound each term of overheadBound by levelCost m / 64 / 7 = levelCost m / 448!
  -- Useful bounds on q, S, rows, depth, tail, repeats, A₀:
  have hq_le : (q m : ℝ) ≤ 2 * T m ^ 4 := by
    rw [q_cast]
    have hgb := (grid_bounds hw.2.1).2
    have h4 : (level m : ℝ) ^ 4 ≤ T m ^ 4 := pow_le_pow_left₀ hlev_pos.le hlev_le_T 4
    linarith
  have hq_ge_T4 : T m ^ 4 ≤ 16 * (q m : ℝ) := by rw [q_cast]; exact hr.grid_fourth
  have hq_pos_r : (0 : ℝ) < q m := by exact_mod_cast q_pos m
  have hS_le : (S m : ℝ) ≤ 128 * T m ^ 24 := by
    rw [S_cast]
    have hsb := (size_bounds hw.2.1).2
    have h24 : (level m : ℝ) ^ 24 ≤ T m ^ 24 := pow_le_pow_left₀ hlev_pos.le hlev_le_T 24
    linarith
  have hdep_le : (depth m : ℝ) ≤ 2 * T m + 6 := by linarith [hr.depth_upper]
  have htail_le : (tail m : ℝ) ≤ 2 * T m := by
    have : (tail m : ℝ) + 8 ≤ depth m := by exact_mod_cast hr.depth_lower
    linarith
  have hT32 : T m ^ 32 < (m : ℝ) / 1000000 := by
    have := (div_lt_iff₀ hp).mp hneg
    linarith
  -- Term 1: S * (tail + 4) * (depth + 64) ≤ 128 * T^24 * (3*T) * (3*T) = 1152 * T^26
  have ht1 : ((S m * (tail m + 4) * (depth m + 64) : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    push_cast
    have h1 : (tail m : ℝ) + 4 ≤ 3 * T m := by linarith
    have h2 : (depth m : ℝ) + 64 ≤ 3 * T m := by linarith
    have h3 : (S m : ℝ) * ((tail m : ℝ) + 4) * ((depth m : ℝ) + 64) ≤ 1152 * T m ^ 26 := by
      have ha : (S m : ℝ) * ((tail m : ℝ) + 4) ≤ (128 * T m ^ 24) * (3 * T m) :=
        mul_le_mul hS_le h1 (by positivity) (by positivity)
      have hb : (S m : ℝ) * ((tail m : ℝ) + 4) * ((depth m : ℝ) + 64) ≤
          ((128 * T m ^ 24) * (3 * T m)) * (3 * T m) :=
        mul_le_mul ha h2 (by positivity) (by positivity)
      linarith [show ((128 * T m ^ 24) * (3 * T m)) * (3 * T m) = 1152 * T m ^ 26 by ring]
    have hT3 : (1 : ℝ) ≤ T m ^ 3 := one_le_pow₀ (by linarith)
    have h29 : 1152 * T m ^ 26 * T m ^ 3 * 1024 ≤ (m : ℝ) := by
      have : 1152 * 1024 * T m ^ 29 ≤ 1000000 * T m ^ 32 := by
        have hT29 : (0 : ℝ) ≤ T m ^ 29 := by positivity
        have h3' : (256 : ℝ) ^ 3 ≤ T m ^ 3 := pow_le_pow_left₀ (by norm_num) hT256 3
        have : T m ^ 32 = T m ^ 29 * T m ^ 3 := by ring
        nlinarith
      linarith
    have : 1152 * T m ^ 26 ≤ ((m : ℝ) / T m ^ 3) / 1024 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Term 2: W / repeats ≤ 8 * q * m / repeats? Wait: W / repeats ≤ 256 * S + (depth - 6) * 3 * S ≤ 1000 * S * T!
  have ht2 : ((W m i / repeats m i : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    have hr_pos : 0 < repeats m i := hr.starting.1
    have hW_div : W m i / repeats m i ≤ 256 * S m + 3 * (depth m - 6) * (S m * (depth m + 64)) := by
      apply Nat.div_le_of_le_mul
      -- Actually W ≤ max (256 * M₀) (n₇) + (depth - 6) * 3 * U_div:
      -- Easier: M₀ = J * repeats ≤ S * repeats, n₇ = N * M₀ ≤ 43 * S * repeats,
      -- stepWidth (n₇) A z = 2*(n₇ + z*A) + A ≤ 2*(43*S + (depth-6)*S)*repeats + S*repeats
      -- ≤ 3 * (depth + 64) * S * repeats!
      have hJM : J m i ≤ S m := by
        have := (width_capacity hm hi).1
        have hu1 : 1 ≤ u i := (profile_width i 6).1
        have := Nat.mul_le_mul_right (J m i) hu1
        omega
      have hN43 : N i ≤ 43 := by
        fin_cases i <;> decide
      have hmi : maxInitial i ≤ 256 := by
        apply Finset.sup_le; intro j hj
        exact ((template_count i).2.2 ⟨j, Finset.mem_range.mp hj⟩).2.trans (profile_bounds i).2.1
      have hmax : max (maxInitial i * M₀ m i) (n₇ m i) ≤ 256 * S m * repeats m i := by
        apply max_le
        · unfold M₀
          have h1 := Nat.mul_le_mul hmi hJM
          have h2 := Nat.mul_le_mul_right (repeats m i) h1
          linarith
        · unfold n₇ M₀
          have h1 : N i * J m i ≤ 256 * S m := Nat.mul_le_mul (by omega) hJM
          have h2 := Nat.mul_le_mul_right (repeats m i) h1
          linarith
      have hstep : ∀ z ∈ Finset.range (depth m - 6),
          stepWidth (n₇ m i) (A m i) z ≤ 3 * (S m * (depth m + 64)) * repeats m i := by
        intro z hz
        have hz' : z < depth m - 6 := Finset.mem_range.mp hz
        unfold stepWidth A n₇ M₀
        have h1 : N i * (J m i * repeats m i) ≤ 43 * (S m * repeats m i) := by
          have := Nat.mul_le_mul_right (repeats m i) (Nat.mul_le_mul hN43 hJM)
          linarith
        have h2 : z * (S m * repeats m i) ≤ depth m * (S m * repeats m i) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : 2 * (N i * (J m i * repeats m i) + z * (S m * repeats m i)) + S m * repeats m i ≤
            2 * (43 * (S m * repeats m i) + depth m * (S m * repeats m i)) + S m * repeats m i := by omega
        have h4 : 3 * (S m * (depth m + 64)) * repeats m i =
            3 * (depth m * (S m * repeats m i)) + 192 * (S m * repeats m i) := by ring
        omega
      have hsum := Finset.sum_le_card_nsmul _ _ _ hstep
      rw [Finset.card_range, smul_eq_mul] at hsum
      unfold W
      linarith [show (256 * S m + 3 * (depth m - 6) * (S m * (depth m + 64))) * repeats m i =
        256 * S m * repeats m i + (depth m - 6) * (3 * (S m * (depth m + 64)) * repeats m i) by ring]
    have hnat : ((W m i / repeats m i : ℕ) : ℝ) ≤ (256 * (S m : ℝ) + 3 * (depth m : ℝ) * ((S m : ℝ) * ((depth m : ℝ) + 64))) := by
      have hsub : (depth m - 6 : ℕ) ≤ depth m := Nat.sub_le _ _
      have hle : W m i / repeats m i ≤ 256 * S m + 3 * depth m * (S m * (depth m + 64)) :=
        hW_div.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hsub)) _)
      exact_mod_cast hle
    have h2 : (depth m : ℝ) + 64 ≤ 3 * T m := by linarith
    have h3 : 256 * (S m : ℝ) + 3 * (depth m : ℝ) * ((S m : ℝ) * ((depth m : ℝ) + 64)) ≤ 40000 * T m ^ 26 := by
      have hd3 : (depth m : ℝ) ≤ 3 * T m := by linarith
      have ha : (S m : ℝ) * ((depth m : ℝ) + 64) ≤ (128 * T m ^ 24) * (3 * T m) :=
        mul_le_mul hS_le h2 (by positivity) (by positivity)
      have hb : (depth m : ℝ) * ((S m : ℝ) * ((depth m : ℝ) + 64)) ≤ (3 * T m) * ((128 * T m ^ 24) * (3 * T m)) :=
        mul_le_mul hd3 ha (by positivity) (by positivity)
      have hT2 : (1 : ℝ) ≤ T m ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [show (3 * T m) * ((128 * T m ^ 24) * (3 * T m)) = 1152 * T m ^ 26 by ring,
        show (S m : ℝ) ≤ 128 * T m ^ 26 by nlinarith]
    have h4 : 40000 * T m ^ 26 * T m ^ 3 * 1024 ≤ (m : ℝ) := by
      have h3' : (256 : ℝ) ^ 3 ≤ T m ^ 3 := pow_le_pow_left₀ (by norm_num) hT256 3
      have : T m ^ 32 = T m ^ 29 * T m ^ 3 := by ring
      have : 40000 * 1024 * T m ^ 29 ≤ 1000000 * T m ^ 32 := by nlinarith [show (0 : ℝ) ≤ T m ^ 29 by positivity]
      linarith
    have : 40000 * T m ^ 26 ≤ ((m : ℝ) / T m ^ 3) / 1024 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Term 3: rows * repeats * (depth + 64) ≤ (m / (2 * q^3)) * (3 * T) ≤ 3 * m * T / (2 * (T^4/16)^3)
  have hrep_bound : (rows m : ℝ) * (repeats m i : ℝ) ≤ (m : ℝ) / (2 * (q m : ℝ) ^ 3) := by
    have hA : (A m i : ℝ) ≤ m := by exact_mod_cast (show A m i ≤ m by have := hr.chain_cost; omega)
    rw [le_div_iff₀ (by positivity)]
    have heq : (rows m : ℝ) * (repeats m i : ℝ) * (2 * (q m : ℝ) ^ 3) = (A m i : ℝ) := by
      rw [A, S, rows, q]
      push_cast; ring
    linarith
  have ht3 : ((rows m * repeats m i * (depth m + 64) : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    push_cast
    have h2 : (depth m : ℝ) + 64 ≤ 3 * T m := by linarith
    have h3 : (rows m : ℝ) * (repeats m i : ℝ) * ((depth m : ℝ) + 64) ≤
        ((m : ℝ) / (2 * (q m : ℝ) ^ 3)) * (3 * T m) :=
      mul_le_mul hrep_bound h2 (by positivity) (by positivity)
    have hq3_ge : T m ^ 12 ≤ 4096 * (q m : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hq_ge_T4 3
      linarith [show (T m ^ 4) ^ 3 = T m ^ 12 by ring,
        show (16 * (q m : ℝ)) ^ 3 = 4096 * (q m : ℝ) ^ 3 by ring]
    have h4 : ((m : ℝ) / (2 * (q m : ℝ) ^ 3)) * (3 * T m) ≤ ((m : ℝ) / T m ^ 3) / 1024 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      have hmul_eq : (m : ℝ) / (2 * (q m : ℝ) ^ 3) * (3 * T m) * 1024 * T m ^ 3 =
          (m : ℝ) * (3072 * T m ^ 4) / (2 * (q m : ℝ) ^ 3) := by ring
      rw [hmul_eq, div_le_iff₀ (by positivity)]
      have hT8 : (256 : ℝ) ^ 8 ≤ T m ^ 8 := pow_le_pow_left₀ (by norm_num) hT256 8
      have hmul : 3072 * T m ^ 4 * 4096 ≤ 2 * T m ^ 12 := by
        have : T m ^ 12 = T m ^ 4 * T m ^ 8 := by ring
        nlinarith [show (0 : ℝ) ≤ T m ^ 4 by positivity]
      have hkey : 3072 * T m ^ 4 ≤ 2 * (q m : ℝ) ^ 3 := by nlinarith
      nlinarith
    linarith
  -- Term 4: up (4 * β) A₀ ≤ 4 * β / A₀ + 1 ≤ 4 * (m^2 / q) / A₀ + 1
  have hA0_ge : (m : ℝ) / (288 * T m) ≤ (A₀ m i : ℝ) := by
    have hfrac := (fraction_bounds hm hi).2.2.1
    have hcap_le : ((table i).cap : ℝ) ≤ 256 := by exact_mod_cast (profile_bounds i).2.1
    have hcap_pos : (0 : ℝ) < (table i).cap := by exact_mod_cast (profile_bounds i).1
    have hph_ge : (2 : ℝ) / 9 ≤ phase m := (phase_range hm).1.le
    have hs256 : (256 : ℝ) ≤ size m := hr.size_large
    have h1 : (1 : ℝ) / size m ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hs256
    have h2 : (1 : ℝ) / 36 ≤ fraction m i := by
      have h3 : (64 : ℝ) * (2 / 9) / 256 ≤ 64 * phase m / (table i).cap := by
        rw [div_le_div_iff₀ (by norm_num) hcap_pos]; nlinarith
      linarith
    have hw_ge : (m : ℝ) / (8 * T m) ≤ width m i := by
      have hw_nn : 0 ≤ width m i := by unfold width; exact mul_nonneg (size_pos m).le (by positivity)
      have hrc_le : roundingCost m ≤ 2 := by
        unfold roundingCost
        have h1' : (4 : ℝ) / rootLevel m ≤ 1 := by
          rw [div_le_one hrl_pos]; exact_mod_cast hrl
        have h2' : 256 * T m ^ 27 / m ≤ 1 := by
          rw [div_le_one hp]
          have hT5 : (256 : ℝ) ^ 5 ≤ T m ^ 5 := pow_le_pow_left₀ (by norm_num) hT256 5
          have : T m ^ 32 = T m ^ 27 * T m ^ 5 := by ring
          nlinarith [show (0 : ℝ) ≤ T m ^ 27 by positivity]
        linarith
      have h3 := (hc i hi).2
      have h4 : ((m : ℝ) - width m i * units m i) * T m ^ 2 ≤ m * 2 :=
        h3.trans (mul_le_mul_of_nonneg_left hrc_le hp.le)
      have h5 : (4 : ℝ) ≤ T m ^ 2 := by nlinarith
      have hwu : (m : ℝ) / 2 ≤ width m i * units m i := by nlinarith
      have hu_le : units m i ≤ 2 * T m := (hu i hi).2.1
      have hmul : width m i * units m i ≤ width m i * (2 * T m) :=
        mul_le_mul_of_nonneg_left hu_le hw_nn
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hM0_ge : (m : ℝ) / (288 * T m) ≤ (M₀ m i : ℝ) := by
      rw [M₀_cast]
      have hw_nn : (0 : ℝ) ≤ width m i := by unfold width; exact mul_nonneg (size_pos m).le (by positivity)
      have hmul := mul_le_mul hw_ge h2 (by norm_num) hw_nn
      linarith [show (m : ℝ) / (8 * T m) * (1 / 36) = (m : ℝ) / (288 * T m) by ring]
    have hw0 : (1 : ℝ) ≤ ((table i).width 0 : ℝ) := by exact_mod_cast (profile_width i 0).1
    have hA0_eq : (A₀ m i : ℝ) = ((table i).width 0 : ℝ) * (M₀ m i : ℝ) := by unfold A₀; push_cast; rfl
    rw [hA0_eq]
    have h1' : (1 : ℝ) * (M₀ m i : ℝ) ≤ ((table i).width 0 : ℝ) * (M₀ m i : ℝ) := mul_le_mul_of_nonneg_right hw0 (by positivity)
    linarith
  have hsqrt_ge : (100000000 : ℝ) ≤ Real.sqrt (T m) := by
    have hsq : (100000000 : ℝ) ^ 2 ≤ T m := by norm_num; linarith
    calc (100000000 : ℝ) = Real.sqrt ((100000000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (T m) := Real.sqrt_le_sqrt hsq
  have hlc_big : (100000000 : ℝ) * ((m : ℝ) / T m ^ 3) ≤ levelCost m := by
    have h1 : (100000000 : ℝ) * ((m : ℝ) / T m ^ 3) ≤ (m : ℝ) / (T m ^ 2 * Real.sqrt (T m)) := by
      rw [show (100000000 : ℝ) * ((m : ℝ) / T m ^ 3) = (100000000 * (m : ℝ)) / T m ^ 3 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt (T m) * Real.sqrt (T m) = T m := Real.mul_self_sqrt hT_pos.le
      have h2 : (100000000 : ℝ) * Real.sqrt (T m) ≤ T m := by
        calc (100000000 : ℝ) * Real.sqrt (T m)
            ≤ Real.sqrt (T m) * Real.sqrt (T m) := mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
          _ = T m := hsq
      have hkey : (100000000 : ℝ) * (T m ^ 2 * Real.sqrt (T m)) ≤ T m ^ 3 := by
        have h3 : T m ^ 2 * ((100000000 : ℝ) * Real.sqrt (T m)) ≤ T m ^ 2 * T m :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg (T m))
        linarith [show T m ^ 2 * ((100000000 : ℝ) * Real.sqrt (T m)) = (100000000 : ℝ) * (T m ^ 2 * Real.sqrt (T m)) by ring,
          show T m ^ 2 * T m = T m ^ 3 by ring]
      have h4 : (m : ℝ) * ((100000000 : ℝ) * (T m ^ 2 * Real.sqrt (T m))) ≤ (m : ℝ) * T m ^ 3 :=
        mul_le_mul_of_nonneg_left hkey hp.le
      linarith [show (m : ℝ) * ((100000000 : ℝ) * (T m ^ 2 * Real.sqrt (T m))) =
        100000000 * (m : ℝ) * (T m ^ 2 * Real.sqrt (T m)) by ring]
    exact h1.trans hlc_ge
  have ht4 : ((up (4 * β m i) (A₀ m i) : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    have hup_lt := (up_bounds (4 * β m i) (A₀ m i) hr.starting.2.2.2).2
    have hA0_pos : (0 : ℝ) < A₀ m i := by exact_mod_cast hr.starting.2.2.2
    have hup_r : (A₀ m i : ℝ) * (up (4 * β m i) (A₀ m i) : ℝ) ≤ 4 * (β m i : ℝ) + (A₀ m i : ℝ) := by
      have : A₀ m i * up (4 * β m i) (A₀ m i) ≤ 4 * β m i + A₀ m i := le_of_lt hup_lt
      exact_mod_cast this
    have hbeta_le : (β m i : ℝ) * (q m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : β m i * q m ≤ m ^ 2 := by rw [hr.beta_mul]; exact hr.cap_square
      exact_mod_cast this
    have hbeta_div : (β m i : ℝ) ≤ 16 * (m : ℝ) ^ 2 / T m ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (β m i : ℝ) * T m ^ 4 ≤ (β m i : ℝ) * (16 * (q m : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_ge_T4 (by positivity)
      linarith
    have h4b : 4 * (β m i : ℝ) / (A₀ m i : ℝ) ≤ 18432 * ((m : ℝ) / T m ^ 3) := by
      rw [div_le_iff₀ hA0_pos]
      have h1 : 18432 * ((m : ℝ) / T m ^ 3) * ((m : ℝ) / (288 * T m)) = 64 * (m : ℝ) ^ 2 / T m ^ 4 := by
        field_simp; ring
      have h2 : 18432 * ((m : ℝ) / T m ^ 3) * ((m : ℝ) / (288 * T m)) ≤
          18432 * ((m : ℝ) / T m ^ 3) * (A₀ m i : ℝ) :=
        mul_le_mul_of_nonneg_left hA0_ge (by positivity)
      have hbeta4 : 4 * (β m i : ℝ) ≤ 64 * (m : ℝ) ^ 2 / T m ^ 4 := by
        have := mul_le_mul_of_nonneg_left hbeta_div (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show (4 : ℝ) * (16 * (m : ℝ) ^ 2 / T m ^ 4) = 64 * (m : ℝ) ^ 2 / T m ^ 4 by ring]
      linarith
    have hup_le : (up (4 * β m i) (A₀ m i) : ℝ) ≤ 4 * (β m i : ℝ) / (A₀ m i : ℝ) + 1 := by
      have hup_r' : (up (4 * β m i) (A₀ m i) : ℝ) * (A₀ m i : ℝ) ≤ 4 * (β m i : ℝ) + (A₀ m i : ℝ) := by
        linarith
      have hdiv : (up (4 * β m i) (A₀ m i) : ℝ) ≤ (4 * (β m i : ℝ) + (A₀ m i : ℝ)) / (A₀ m i : ℝ) :=
        (le_div_iff₀ hA0_pos).mpr hup_r'
      linarith [show (4 * (β m i : ℝ) + (A₀ m i : ℝ)) / (A₀ m i : ℝ) =
        4 * (β m i : ℝ) / (A₀ m i : ℝ) + 1 by field_simp]
    have h1_le : (1 : ℝ) ≤ (m : ℝ) / T m ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : T m ^ 3 ≤ T m ^ 32 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith
    linarith
  -- Term 5: (rows * repeats * (W + repeats)) / A₀ ≤ (4 * m^2 / q^2) / A₀ ≤ 1152 * 256 * m / T^7
  have ht5 : (((rows m * repeats m i * (W m i + repeats m i)) / A₀ m i : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    have hA0_pos : (0 : ℝ) < A₀ m i := by exact_mod_cast hr.starting.2.2.2
    have hdiv_le : (((rows m * repeats m i * (W m i + repeats m i)) / A₀ m i : ℕ) : ℝ) ≤
        ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) / (A₀ m i : ℝ) := by
      rw [le_div_iff₀ hA0_pos]
      exact_mod_cast Nat.div_mul_le_self (rows m * repeats m i * (W m i + repeats m i)) (A₀ m i)
    have herr : ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) * (q m : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      exact_mod_cast row_error_q2 m i hr
    have hq2_ge : T m ^ 8 ≤ 256 * (q m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hq_ge_T4 2
      linarith [show (T m ^ 4) ^ 2 = T m ^ 8 by ring, show (16 * (q m : ℝ)) ^ 2 = 256 * (q m : ℝ) ^ 2 by ring]
    have hnum_le : ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) ≤ 1024 * (m : ℝ) ^ 2 / T m ^ 8 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) * T m ^ 8 ≤
          ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) * (256 * (q m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hq2_ge (by positivity)
      linarith
    have hquot : ((rows m * repeats m i * (W m i + repeats m i) : ℕ) : ℝ) / (A₀ m i : ℝ) ≤
        (m : ℝ) / T m ^ 3 := by
      rw [div_le_iff₀ hA0_pos]
      have h1 : ((m : ℝ) / T m ^ 3) * ((m : ℝ) / (288 * T m)) = (m : ℝ) ^ 2 / (288 * T m ^ 4) := by
        field_simp
      have h2 : ((m : ℝ) / T m ^ 3) * ((m : ℝ) / (288 * T m)) ≤ ((m : ℝ) / T m ^ 3) * (A₀ m i : ℝ) :=
        mul_le_mul_of_nonneg_left hA0_ge (by positivity)
      have h3 : 1024 * (m : ℝ) ^ 2 / T m ^ 8 ≤ (m : ℝ) ^ 2 / (288 * T m ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hT4 : (1000000 : ℝ) ≤ T m ^ 4 := by
          have : (256 : ℝ) ^ 4 ≤ T m ^ 4 := pow_le_pow_left₀ (by norm_num) hT256 4
          linarith
        have h1' : (1024 : ℝ) * 288 ≤ T m ^ 4 := by linarith
        have h2' : 1024 * (m : ℝ) ^ 2 * (288 * T m ^ 4) = ((1024 * 288) * ((m : ℝ) ^ 2 * T m ^ 4)) := by ring
        have h3' : (m : ℝ) ^ 2 * T m ^ 8 = T m ^ 4 * ((m : ℝ) ^ 2 * T m ^ 4) := by ring
        rw [h2', h3']
        exact mul_le_mul_of_nonneg_right h1' (by positivity)
      linarith
    linarith
  -- Term 6: depth m + 256 ≤ levelCost m / 1024
  have ht6 : ((depth m + 256 : ℕ) : ℝ) ≤ levelCost m / 1024 := by
    push_cast
    have h1 : (depth m : ℝ) + 256 ≤ 3 * T m := by linarith
    have h2 : 3 * T m * T m ^ 3 * 1024 ≤ (m : ℝ) := by
      have : T m ^ 4 ≤ T m ^ 32 := pow_le_pow_right₀ (by linarith) (by decide)
      have : 3 * T m * T m ^ 3 * 1024 = 3072 * T m ^ 4 := by ring
      linarith
    have h3 : 3 * T m ≤ ((m : ℝ) / T m ^ 3) / 1024 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      linarith
    linarith
  -- Combine all 6 terms: 64 * (6 * levelCost / 1024) = (384 / 1024) * levelCost ≤ levelCost!
  have hlc_nn : 0 ≤ levelCost m := by unfold levelCost rootLevel; positivity
  unfold overheadBound
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at ht1 ht2 ht3 ht4 ht5 ht6 ⊢
  linarith

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
