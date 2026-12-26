import Mathlib.Tactic
import BudgetAsymptotics.Segment
import SegmentTransfer.Packing

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.SecondTerm
open Filter
open scoped Topology

noncomputable section

/-- Initial per-copy length of chunk `c < S m` (before multiplying by `repeats m i`). -/
def chunkInitLen (m : ℕ) (i : Fin 8) (c : ℕ) : ℕ :=
  if c < u i * J m i then
    initial i (c / J m i) * M₀ m i
  else
    n₇ m i

/-- Exact sum of initial chunk lengths over `c ∈ range (S m)` times `repeats m i`
equals `firstLength m i`. -/
theorem sum_chunkInitLen_mul (m : ℕ) (i : Fin 8) (h : Room m i) :
    (∑ c ∈ Finset.range (S m), chunkInitLen m i c) * repeats m i = firstLength m i := by
  have hcap := (width_capacity h.phase_large h.selected).1
  have hM0 := h.starting.2.1
  have hJpos : 0 < J m i := Nat.pos_of_mul_pos_right hM0
  have hsplit : Finset.range (S m) =
      Finset.range (u i * J m i) ∪ Finset.Ico (u i * J m i) (S m) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (u i * J m i)) (Finset.Ico (u i * J m i) (S m)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ c ∈ Finset.range (u i * J m i), chunkInitLen m i c =
      (∑ j ∈ Finset.range (u i), initial i j) * (J m i * M₀ m i) := by
    have hcongr : ∑ c ∈ Finset.range (u i * J m i), chunkInitLen m i c =
        ∑ c ∈ Finset.range (u i * J m i), initial i (c / J m i) * M₀ m i := by
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [chunkInitLen, Finset.mem_range.mp hc]
    rw [hcongr, ← Finset.sum_mul]
    have hdiv : ∑ c ∈ Finset.range (u i * J m i), initial i (c / J m i) =
        (∑ j ∈ Finset.range (u i), initial i j) * J m i := by
      have hbij : ∑ c ∈ Finset.range (u i * J m i), initial i (c / J m i) =
          ∑ p ∈ Finset.range (u i) ×ˢ Finset.range (J m i), initial i p.1 := by
        refine Finset.sum_bij (fun c _ => (c / J m i, c % J m i)) ?_ ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_range] at hc
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt c hJpos⟩
        · intro c₁ _ c₂ _ heq
          have hq : c₁ / J m i = c₂ / J m i := congrArg Prod.fst heq
          have hr : c₁ % J m i = c₂ % J m i := congrArg Prod.snd heq
          have e1 := Nat.div_add_mod c₁ (J m i)
          have e2 := Nat.div_add_mod c₂ (J m i)
          rw [← e1, ← e2, hq, hr]
        · intro p hp
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          refine ⟨p.1 * J m i + p.2, ?_, ?_⟩
          · rw [Finset.mem_range]
            have h1 : p.1 + 1 ≤ u i := hp.1
            have h2 : (p.1 + 1) * J m i ≤ u i * J m i := Nat.mul_le_mul_right _ h1
            nlinarith [hp.2]
          · ext
            · simp [Nat.add_div_of_dvd_right (dvd_mul_left (J m i) p.1),
                Nat.mul_div_cancel _ hJpos, Nat.div_eq_of_lt hp.2]
            · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [← Finset.mul_sum, mul_comm]
    rw [hdiv, mul_assoc]
  have h2 : ∑ c ∈ Finset.Ico (u i * J m i) (S m), chunkInitLen m i c =
      (S m - u i * J m i) * n₇ m i := by
    have hcongr : ∑ c ∈ Finset.Ico (u i * J m i) (S m), chunkInitLen m i c =
        ∑ _c ∈ Finset.Ico (u i * J m i) (S m), n₇ m i := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hge : ¬ (c < u i * J m i) := by
        have := (Finset.mem_Ico.mp hc).1
        omega
      simp [chunkInitLen, hge]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [h1, h2, Nat.add_mul, firstLength]
  have heq1 : (∑ j ∈ Finset.range (u i), initial i j) * (J m i * M₀ m i) * repeats m i =
      (∑ j ∈ Finset.range (u i), initial i j) * M₀ m i ^ 2 := by
    unfold M₀; ring
  have heq2 : (S m - u i * J m i) * n₇ m i * repeats m i =
      (A m i - u i * M₀ m i) * n₇ m i := by
    unfold A M₀
    rw [Nat.mul_right_comm, Nat.sub_mul, Nat.mul_assoc]
  rw [heq1, heq2]

/-- Piece widths of chunk `c < S m` for `step : Fin (tail m + 1)`. -/
def chunkPieceW (m : ℕ) (i : Fin 8) (c : ℕ) (step : Fin (tail m + 1)) : ℕ :=
  if step.val = 0 then
    chunkInitLen m i c + ∑ z ∈ Finset.range (depth m - 6 - tail m), stepWidth (n₇ m i) (A m i) z
  else
    stepWidth (n₇ m i) (A m i) (depth m - 6 - tail m + (step.val - 1))

/-- The total width of chunk `c` across its long piece and all `tail m` short pieces. -/
theorem chunkTotal_eq (m : ℕ) (i : Fin 8) (h : Room m i) (c : ℕ) :
    chunkTotal (chunkPieceW m i) c =
      chunkInitLen m i c + ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z := by
  have hdl : tail m + 8 ≤ depth m := h.depth_lower
  unfold chunkTotal
  rw [Fin.sum_univ_succ]
  have h0 : chunkPieceW m i c 0 =
      chunkInitLen m i c + ∑ z ∈ Finset.range (depth m - 6 - tail m), stepWidth (n₇ m i) (A m i) z := by
    simp [chunkPieceW]
  rw [h0, Nat.add_assoc]
  congr 1
  have h1 : (∑ j : Fin (tail m), chunkPieceW m i c j.succ) =
      ∑ j ∈ Finset.range (tail m), stepWidth (n₇ m i) (A m i) (depth m - 6 - tail m + j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [chunkPieceW]
  rw [h1]
  have hsplit : depth m - 6 = (depth m - 6 - tail m) + tail m := by omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]

/-- Every chunk's total width is at most `W m i`. -/
theorem chunkTotal_le_W (m : ℕ) (i : Fin 8) (h : Room m i) (c : ℕ) :
    chunkTotal (chunkPieceW m i) c ≤ W m i := by
  rw [chunkTotal_eq m i h c, W]
  apply Nat.add_le_add_right
  unfold chunkInitLen
  split_ifs with hc
  · apply le_trans _ (le_max_left _ _)
    apply Nat.mul_le_mul_right
    have hM0 := h.starting.2.1
    have hJpos : 0 < J m i := Nat.pos_of_mul_pos_right hM0
    have hlt : c / J m i < u i := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact Finset.le_sup (f := initial i) (Finset.mem_range.mpr hlt)
  · exact le_max_right _ _

/-- The sum of all `S m` chunks' total widths times `repeats m i` equals `actual m i`. -/
theorem sum_chunkTotal_mul (m : ℕ) (i : Fin 8) (h : Room m i) :
    (∑ c ∈ Finset.range (S m), chunkTotal (chunkPieceW m i) c) * repeats m i = actual m i := by
  have hcongr : ∑ c ∈ Finset.range (S m), chunkTotal (chunkPieceW m i) c =
      (∑ c ∈ Finset.range (S m), chunkInitLen m i c) +
      S m * ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z := by
    trans ∑ c ∈ Finset.range (S m),
        (chunkInitLen m i c + ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z)
    · exact Finset.sum_congr rfl fun c _ => chunkTotal_eq m i h c
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hcongr, Nat.add_mul, sum_chunkInitLen_mul m i h, actual, A]
  ring

/-- `repeats m i` divides `actual m i`, and the exact quotient is `∑ c < S m, chunkTotal c`. -/
theorem sum_chunkTotal_eq_div (m : ℕ) (i : Fin 8) (h : Room m i) :
    ∑ c ∈ Finset.range (S m), chunkTotal (chunkPieceW m i) c = actual m i / repeats m i := by
  have hr : 0 < repeats m i := h.starting.1
  rw [← sum_chunkTotal_mul m i h, Nat.mul_div_cancel _ hr]

/-- The strict capacity bound required by `Packing.runPack_complete`. -/
theorem pack_capacity_holds (m : ℕ) (i : Fin 8) (h : Room m i) :
    (∑ c ∈ Finset.range (S m), chunkTotal (chunkPieceW m i) c) + rows m * W m i ≤
      rows m * rowLength m i := by
  have hr : 0 < repeats m i := h.starting.1
  have hG : 0 < rows m := pow_pos (q_pos m) 3
  have hu := (up_bounds (actual m i) (rows m * repeats m i ^ 2) (by positivity)).1
  have hdiv : actual m i / repeats m i ≤
      rows m * (repeats m i * up (actual m i) (rows m * repeats m i ^ 2)) := by
    apply Nat.div_le_of_le_mul
    calc
      actual m i ≤ rows m * repeats m i ^ 2 * up (actual m i) (rows m * repeats m i ^ 2) := hu
      _ = repeats m i * (rows m * (repeats m i * up (actual m i) (rows m * repeats m i ^ 2))) := by
        ring
  rw [sum_chunkTotal_eq_div m i h, rowLength, Nat.mul_add]
  omega

/-- Degree cap `b_s` for layer `s ≥ 6`: `b_s = (table i).cap * M₀ m i * 2 ^ (s - 6)`. -/
def bCap (m : ℕ) (i : Fin 8) (s : ℕ) : ℕ :=
  (table i).cap * M₀ m i * 2 ^ (s - 6)

/-- At `s = depth m`, `bCap m i (depth m) = capacity m i`. -/
theorem bCap_depth (m : ℕ) (i : Fin 8) : bCap m i (depth m) = capacity m i := rfl

/-- At `s = depth m - tail m`, `bCap m i (depth m - tail m) = β m i`. -/
theorem bCap_s0 (m : ℕ) (i : Fin 8) (h : Room m i) :
    bCap m i (depth m - tail m) = β m i := by
  have hdl := h.depth_lower
  have hq := q_pos m
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [h.beta_mul]
  unfold bCap capacity q
  have he : depth m - tail m - 6 + tail m = depth m - 6 := by omega
  calc
    (table i).cap * M₀ m i * 2 ^ (depth m - tail m - 6) * 2 ^ tail m
        = (table i).cap * M₀ m i * (2 ^ (depth m - tail m - 6) * 2 ^ tail m) := by ring
    _ = (table i).cap * M₀ m i * 2 ^ (depth m - tail m - 6 + tail m) := by rw [← pow_add]
    _ = (table i).cap * M₀ m i * 2 ^ (depth m - 6) := by rw [he]

/-- Exact integer destination row map `y_s = ⌊α_s * y⌋` for `s = s_0 + step.val`. -/
def destRow (m : ℕ) (i : Fin 8) (y : ℕ) (step : Fin (tail m + 1)) : ℕ :=
  if step.val = 0 then y
  else
    let s := depth m - tail m + step.val
    let num := q m * actual m i - (q m - 1) * (bCap m i s - β m i)
    (y * num) / (q m * actual m i)

/-- `destRow` maps `step = 0` to `y` itself. -/
theorem destRow_zero (m : ℕ) (i : Fin 8) (y : ℕ) : destRow m i y 0 = y := by
  simp [destRow]

/-- `destRow` never exceeds `y`. -/
theorem destRow_le (m : ℕ) (i : Fin 8) (y : ℕ) (step : Fin (tail m + 1)) :
    destRow m i y step ≤ y := by
  unfold destRow
  split_ifs with h0
  · exact le_rfl
  · by_cases hd : q m * actual m i = 0
    · simp [hd]
    · apply Nat.div_le_of_le_mul
      have hsub : q m * actual m i - (q m - 1) * (bCap m i (depth m - tail m + step.val) - β m i) ≤
          q m * actual m i := Nat.sub_le _ _
      calc
        y * (q m * actual m i - (q m - 1) * (bCap m i (depth m - tail m + step.val) - β m i))
            ≤ y * (q m * actual m i) := Nat.mul_le_mul_left y hsub
        _ = q m * actual m i * y := by ring

/-- `Fin (rows m)`-valued destination row map for `Packing.runPack`. -/
def segRowMap (m : ℕ) (i : Fin 8) (step : Fin (tail m + 1)) (y : Fin (rows m)) : Fin (rows m) :=
  ⟨destRow m i y.val step, lt_of_le_of_lt (destRow_le m i y.val step) y.isLt⟩

/-- When `den < 2 * num`, the floor map `y' ↦ (y' * num) / den` has at most 2 preimages
of any target `y`. -/
lemma card_preimage_floor_le_two {G num den : ℕ} (hden : 0 < den) (hgt : den < 2 * num) (y : ℕ) :
    (Finset.univ.filter fun y' : Fin G => (y'.val * num) / den = y).card ≤ 2 := by
  set S := Finset.univ.filter fun y' : Fin G => (y'.val * num) / den = y
  by_contra h3
  have hge3 : 3 ≤ S.card := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne
  let b := S.max' hne
  have haS : a ∈ S := Finset.min'_mem S hne
  have hbS : b ∈ S := Finset.max'_mem S hne
  have hsub : S ⊆ Finset.univ.filter fun x : Fin G => a.val ≤ x.val ∧ x.val ≤ b.val := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hcard_le : S.card ≤ b.val - a.val + 1 := by
    calc S.card ≤ (Finset.univ.filter fun x : Fin G => a.val ≤ x.val ∧ x.val ≤ b.val).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc a.val b.val).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) (fun _ _ _ _ h => Fin.ext h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Icc] at hx ⊢
          exact hx
      _ = b.val - a.val + 1 := by have hab : a.val ≤ b.val := Finset.min'_le S b hbS; rw [Nat.card_Icc]; omega
  have hdiff : a.val + 2 ≤ b.val := by omega
  have ha_eq : (a.val * num) / den = y := (Finset.mem_filter.mp haS).2
  have hb_eq : (b.val * num) / den = y := (Finset.mem_filter.mp hbS).2
  have hlo : y * den ≤ a.val * num := by
    rw [← ha_eq]; exact Nat.div_mul_le_self (a.val * num) den
  have hhi : b.val * num < (y + 1) * den := by
    have := Nat.lt_mul_div_succ (b.val * num) hden
    rw [hb_eq] at this
    linarith
  have hmul : (a.val + 2) * num ≤ b.val * num := Nat.mul_le_mul_right num hdiff
  nlinarith

/-- Minimum long-piece width across all chunks. -/
def minLong (m : ℕ) (i : Fin 8) : ℕ :=
  ∑ z ∈ Finset.range (depth m - 6 - tail m), stepWidth (n₇ m i) (A m i) z

lemma minLong_le_chunkPieceW0 (m : ℕ) (i : Fin 8) (c : ℕ) :
    minLong m i ≤ chunkPieceW m i c 0 := by
  unfold chunkPieceW minLong
  simp

/-- Spillover bound: if `2 * capacity m i ≤ actual m i` and `2 * tail m * (3 * m) ≤ minLong m i`,
then any row `y` receives total incoming short-piece load `≤ rowLength m i` from larger rows. -/
theorem seg_spill_le (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i)
    (st : PackState (rows m) (S m)) (y : Fin (rows m))
    (hinv : LoadInv (chunkPieceW m i) (segRowMap m i) st)
    (habove : ∀ c < st.nextChunk, y.val < (st.assigned c).val)
    (hload_above : ∀ y' : Fin (rows m), y.val < y'.val → st.load y' ≤ rowLength m i) :
    st.load y ≤ rowLength m i := by
  have hL := rowLength m i
  have hdl := h.depth_lower
  have hu := h.chain_cost
  -- Every short step width is ≤ 3 * m
  have hshort_le : ∀ j : Fin (tail m), ∀ c, chunkPieceW m i c j.succ ≤ 3 * m := by
    intro j c
    simp only [chunkPieceW, Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hz : depth m - 6 - tail m + j.val < depth m - 6 := by omega
    have hm := Nat.mul_le_mul_right (A m i) hz.le
    unfold U at hu
    unfold stepWidth
    omega
  -- Express st.load y using LoadInv
  rw [hinv.2 y]
  -- Swap sum over c and step, drop step = 0 since assigned c > y
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succ]
  have hzero : ∑ c ∈ Finset.range st.nextChunk,
      (if segRowMap m i 0 (st.assigned c) = y then chunkPieceW m i c 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hgt := habove c (Finset.mem_range.mp hc)
    have hne : segRowMap m i 0 (st.assigned c) ≠ y := by
      intro heq
      have hv : (segRowMap m i 0 (st.assigned c)).val = y.val := congrArg Fin.val heq
      simp only [segRowMap, destRow_zero] at hv
      omega
    simp [hne]
  rw [hzero, zero_add]
  -- For each short step j, group by source row y' = st.assigned c
  have hstep_le : ∀ j : Fin (tail m),
      (∑ c ∈ Finset.range st.nextChunk,
        if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) *
      minLong m i ≤ 2 * (3 * m) * rowLength m i := by
    intro j
    let P := Finset.univ.filter fun y' : Fin (rows m) =>
      y.val < y'.val ∧ segRowMap m i j.succ y' = y
    have hP_card : P.card ≤ 2 := by
      have hsub : P ⊆ Finset.univ.filter fun y' : Fin (rows m) =>
          (y'.val * (q m * actual m i - (q m - 1) * (bCap m i (depth m - tail m + j.succ.val) - β m i))) /
            (q m * actual m i) = y.val := by
        intro y' hy'
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
        have hv := congrArg Fin.val hy'.2
        simpa [segRowMap, destRow] using hv
      refine (Finset.card_le_card hsub).trans (card_preimage_floor_le_two ?_ ?_ y.val)
      · exact Nat.mul_pos (q_pos m) hact_pos
      · have hq1 : 1 ≤ q m := q_pos m
        have hb_le : bCap m i (depth m - tail m + j.succ.val) ≤ capacity m i := by
          unfold bCap capacity
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hsub_le : (q m - 1) * (bCap m i (depth m - tail m + j.succ.val) - β m i) ≤
            (q m - 1) * capacity m i := Nat.mul_le_mul_left _ (by omega)
        have hmul_lt : 2 * ((q m - 1) * capacity m i) < q m * actual m i := by
          have h1 : 2 * capacity m i ≤ actual m i := hcap2
          have h2 : (q m - 1) * (2 * capacity m i) ≤ (q m - 1) * actual m i :=
            Nat.mul_le_mul_left _ h1
          have h3 : (q m - 1) * actual m i < q m * actual m i := by
            have : q m - 1 < q m := by omega
            exact Nat.mul_lt_mul_of_pos_right this hact_pos
          linarith
        omega
    -- Bound the sum over c by summing over y' ∈ P of (number of c with assigned c = y') * (3 * m)
    have hsum_le : (∑ c ∈ Finset.range st.nextChunk,
        if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) ≤
        ∑ y' ∈ P, ((Finset.range st.nextChunk).filter fun c => st.assigned c = y').card * (3 * m) := by
      have h1 : (∑ c ∈ Finset.range st.nextChunk,
          if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) ≤
          ∑ c ∈ Finset.range st.nextChunk,
            if st.assigned c ∈ P then 3 * m else 0 := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hgt := habove c (Finset.mem_range.mp hc)
        by_cases heq : segRowMap m i j.succ (st.assigned c) = y
        · have hmem : st.assigned c ∈ P := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hgt, heq⟩
          simp [heq, hmem, hshort_le j c]
        · simp [heq]
      refine h1.trans_eq ?_
      trans ∑ c ∈ Finset.range st.nextChunk, ∑ y' ∈ P, if st.assigned c = y' then 3 * m else 0
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hmem : st.assigned c ∈ P
        · simp [hmem]
        · simp only [hmem, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun y' hy' => ?_
          have hne : st.assigned c ≠ y' := fun heq => hmem (heq ▸ hy')
          simp [hne]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    -- For each y' ∈ P, card {c | assigned c = y'} * minLong ≤ st.load y' ≤ rowLength m i
    have hcard_long : ∀ y' ∈ P,
        ((Finset.range st.nextChunk).filter fun c => st.assigned c = y').card * minLong m i ≤
          rowLength m i := by
      intro y' hy'
      have hy'_gt : y.val < y'.val := (Finset.mem_filter.mp hy').2.1
      have hly' : st.load y' ≤ rowLength m i := hload_above y' hy'_gt
      refine le_trans ?_ hly'
      rw [hinv.2 y']
      calc
        ((Finset.range st.nextChunk).filter fun c => st.assigned c = y').card * minLong m i
            = ∑ _c ∈ (Finset.range st.nextChunk).filter (fun c => st.assigned c = y'), minLong m i := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ (Finset.range st.nextChunk).filter (fun c => st.assigned c = y'),
              ∑ s : Fin (tail m + 1), if segRowMap m i s (st.assigned c) = y' then chunkPieceW m i c s else 0 := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hass : st.assigned c = y' := (Finset.mem_filter.mp hc).2
              have h0le : (if segRowMap m i 0 (st.assigned c) = y' then chunkPieceW m i c 0 else 0) ≤
                  ∑ s : Fin (tail m + 1), if segRowMap m i s (st.assigned c) = y' then chunkPieceW m i c s else 0 :=
                Finset.single_le_sum (f := fun s : Fin (tail m + 1) => if segRowMap m i s (st.assigned c) = y' then chunkPieceW m i c s else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
              have h0eq : segRowMap m i 0 (st.assigned c) = y' := by
                ext; simp [segRowMap, destRow_zero, hass]
              simp only [h0eq, ↓reduceIte] at h0le
              exact (minLong_le_chunkPieceW0 m i c).trans h0le
        _ ≤ ∑ c ∈ Finset.range st.nextChunk,
              ∑ s : Fin (tail m + 1), if segRowMap m i s (st.assigned c) = y' then chunkPieceW m i c s else 0 :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc
      (∑ c ∈ Finset.range st.nextChunk,
          if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) * minLong m i
          ≤ (∑ y' ∈ P, ((Finset.range st.nextChunk).filter fun c => st.assigned c = y').card * (3 * m)) * minLong m i :=
            Nat.mul_le_mul_right _ hsum_le
      _ = ∑ y' ∈ P, (((Finset.range st.nextChunk).filter fun c => st.assigned c = y').card * minLong m i) * (3 * m) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y' _ => by ring
      _ ≤ ∑ _y' ∈ P, rowLength m i * (3 * m) :=
            Finset.sum_le_sum fun y' hy' => Nat.mul_le_mul_right _ (hcard_long y' hy')
      _ = P.card * (rowLength m i * (3 * m)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (rowLength m i * (3 * m)) := Nat.mul_le_mul_right _ hP_card
      _ = 2 * (3 * m) * rowLength m i := by ring
  -- Sum over all j : Fin (tail m)
  by_cases hml : minLong m i = 0
  · have htail0 : tail m = 0 := by
      have hmpos : 0 < m := h.positive
      nlinarith [hlong]
    have hempty : IsEmpty (Fin (tail m)) := by rw [htail0]; infer_instance
    simp [Finset.univ_eq_empty]
  · have hml_pos : 0 < minLong m i := Nat.pos_of_ne_zero hml
    apply Nat.le_of_mul_le_mul_right _ hml_pos
    calc
      (∑ j : Fin (tail m), ∑ c ∈ Finset.range st.nextChunk,
          if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) * minLong m i
          = ∑ j : Fin (tail m), (∑ c ∈ Finset.range st.nextChunk,
              if segRowMap m i j.succ (st.assigned c) = y then chunkPieceW m i c j.succ else 0) * minLong m i :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _j : Fin (tail m), 2 * (3 * m) * rowLength m i :=
            Finset.sum_le_sum fun j _ => hstep_le j
      _ = tail m * (2 * (3 * m) * rowLength m i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = rowLength m i * (2 * tail m * (3 * m)) := by ring
      _ ≤ rowLength m i * minLong m i := Nat.mul_le_mul_left _ hlong

/-- Complete verified packing of all `S m` chunks into `rows m` rows of cell length `rowLength m i`. -/
theorem segment_pack_complete (m : ℕ) (i : Fin 8) (h : Room m i)
    (hcap2 : 2 * capacity m i ≤ actual m i)
    (hlong : 2 * tail m * (3 * m) ≤ minLong m i)
    (hact_pos : 0 < actual m i) :
    let st := runPack (G := rows m) (k := tail m) (S m) (pow_pos (q_pos m) 3)
      (rowLength m i) (chunkPieceW m i) (segRowMap m i)
    st.nextChunk = S m ∧
    LoadInv (chunkPieceW m i) (segRowMap m i) st ∧
    ∀ r : Fin (rows m), st.load r ≤ rowLength m i := by
  exact runPack_complete (S m) (pow_pos (q_pos m) 3) (rowLength m i) (W m i)
    (chunkPieceW m i) (segRowMap m i)
    (fun s y => destRow_le m i y.val s)
    (fun c _ => chunkTotal_le_W m i h c)
    (fun st y hinv habove hload => seg_spill_le m i h hcap2 hlong hact_pos st y hinv habove hload)
    (pack_capacity_holds m i h)

/-- Every step width `e_s = stepWidth (n₇ m i) (A m i) (s - 7)` is at most `bCap m i (s - 1)`. -/
theorem stepWidth_le_bCap (m : ℕ) (i : Fin 8) (h : Room m i) (z : ℕ) :
    stepWidth (n₇ m i) (A m i) z ≤ bCap m i (z + 6) := by
  have hfb := first_bounds h.phase_large h.selected h.size_large
  have hsb := step_bound hfb.1 hfb.2 z
  simpa [bCap] using hsb

theorem repeats_dvd_M0 (m : ℕ) (i : Fin 8) : repeats m i ∣ M₀ m i := dvd_mul_left _ _
theorem repeats_dvd_A (m : ℕ) (i : Fin 8) : repeats m i ∣ A m i := dvd_mul_left _ _
theorem repeats_dvd_n7 (m : ℕ) (i : Fin 8) : repeats m i ∣ n₇ m i :=
  dvd_mul_of_dvd_right (repeats_dvd_M0 m i) _
theorem repeats_dvd_U (m : ℕ) (i : Fin 8) : repeats m i ∣ U m i :=
  dvd_add (repeats_dvd_n7 m i) (dvd_mul_of_dvd_right (repeats_dvd_A m i) _)

theorem repeats_dvd_stepWidth (m : ℕ) (i : Fin 8) (z : ℕ) :
    repeats m i ∣ stepWidth (n₇ m i) (A m i) z := by
  unfold stepWidth
  exact dvd_add (dvd_mul_of_dvd_right (dvd_add (repeats_dvd_n7 m i)
    (dvd_mul_of_dvd_right (repeats_dvd_A m i) _)) _) (repeats_dvd_A m i)

theorem repeats_dvd_chunkInitLen (m : ℕ) (i : Fin 8) (c : ℕ) :
    repeats m i ∣ chunkInitLen m i c := by
  unfold chunkInitLen
  split_ifs
  · exact dvd_mul_of_dvd_right (repeats_dvd_M0 m i) _
  · exact repeats_dvd_n7 m i

theorem repeats_dvd_chunkPieceW (m : ℕ) (i : Fin 8) (c : ℕ) (step : Fin (tail m + 1)) :
    repeats m i ∣ chunkPieceW m i c step := by
  unfold chunkPieceW
  split_ifs
  · exact dvd_add (repeats_dvd_chunkInitLen m i c)
      (Finset.dvd_sum fun z _ => repeats_dvd_stepWidth m i z)
  · exact repeats_dvd_stepWidth m i _

theorem repeats_dvd_W (m : ℕ) (i : Fin 8) : repeats m i ∣ W m i := by
  unfold W
  apply dvd_add
  · by_cases hle : maxInitial i * M₀ m i ≤ n₇ m i
    · rw [max_eq_right hle]; exact repeats_dvd_n7 m i
    · rw [max_eq_left (Nat.le_of_not_le hle)]
      exact dvd_mul_of_dvd_right (repeats_dvd_M0 m i) _
  · exact Finset.dvd_sum fun z _ => repeats_dvd_stepWidth m i z

theorem repeats_dvd_rowLength (m : ℕ) (i : Fin 8) : repeats m i ∣ rowLength m i := by
  unfold rowLength
  exact dvd_add (dvd_mul_right _ _) (repeats_dvd_W m i)

end

#print axioms segment_pack_complete

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
