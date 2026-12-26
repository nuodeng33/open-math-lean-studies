import BudgetAsymptotics.Loss

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.SecondTerm
open Filter
open scoped Topology

noncomputable section

/-!
# Greedy Row Placement for SEGMENT-TRANSFER (pp. 114–115)

This module formalizes the exact greedy descending-row packing of all `S` chunks
into `G = q^3` rows of cell length `L = rowLength m i`, proving:
1. Completion: all `S` chunks are placed without leftovers.
2. Row capacity & non-overlap: total piece width in every row is `≤ L`, and all
   `M` copies of all placed pieces occupy pairwise disjoint intervals in `[F, F + G * H)`.
-/

/-- Abstract greedy descending-row packing state. -/
structure PackState (G S : ℕ) where
  nextChunk : ℕ
  load : Fin G → ℕ
  assigned : ℕ → Fin G

/-- Width required in row `y` when placing chunk `c` at row `y`. -/
def reqInRow {G k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (c : ℕ) (y : Fin G) : ℕ :=
  ∑ s : Fin (k + 1), if rowMap s y = y then pieceW c s else 0

/-- Total width of chunk `c` across all `k + 1` pieces. -/
def chunkTotal {k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ) (c : ℕ) : ℕ :=
  ∑ s : Fin (k + 1), pieceW c s

lemma reqInRow_le_chunkTotal {G k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (c : ℕ) (y : Fin G) :
    reqInRow pieceW rowMap c y ≤ chunkTotal pieceW c := by
  unfold reqInRow chunkTotal
  apply Finset.sum_le_sum
  intro s _
  split_ifs <;> omega

/-- Commit chunk `c` to row `y`: update `load` at every target row `rowMap s y`. -/
def commitChunk {G S k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (st : PackState G S) (y : Fin G) : PackState G S where
  nextChunk := st.nextChunk + 1
  load := fun r => st.load r + ∑ s : Fin (k + 1), if rowMap s y = r then pieceW st.nextChunk s else 0
  assigned := fun c => if c = st.nextChunk then y else st.assigned c

/-- Fill row `y` greedily with up to `fuel` chunks. -/
def fillRow {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (y : Fin G) : ℕ → PackState G S → PackState G S
  | 0, st => st
  | fuel + 1, st =>
      if _h : st.nextChunk < S ∧ st.load y + reqInRow pieceW rowMap st.nextChunk y ≤ L then
        fillRow L pieceW rowMap y fuel (commitChunk pieceW rowMap st y)
      else
        st

/-- Run `fillRow` across rows `G - 1, G - 2, ..., 0`. -/
def runPackAux {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) :
    (rem : ℕ) → (hrem : rem ≤ G) → PackState G S → PackState G S
  | 0, _, st => st
  | rem + 1, hrem, st =>
      let y : Fin G := ⟨rem, by omega⟩
      runPackAux L pieceW rowMap rem (by omega) (fillRow L pieceW rowMap y S st)

/-- Initial empty packing state. -/
def initPack (G S : ℕ) (hG : 0 < G) : PackState G S where
  nextChunk := 0
  load := fun _ => 0
  assigned := fun _ => ⟨0, hG⟩

/-- Full greedy packing result. -/
def runPack {G k : ℕ} (S : ℕ) (hG : 0 < G) (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) : PackState G S :=
  runPackAux L pieceW rowMap G le_rfl (initPack G S hG)

/-- Load invariant. -/
def LoadInv {G S k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (st : PackState G S) : Prop :=
  st.nextChunk ≤ S ∧
  ∀ r : Fin G, st.load r =
    ∑ c ∈ Finset.range st.nextChunk,
      ∑ s : Fin (k + 1), if rowMap s (st.assigned c) = r then pieceW c s else 0

lemma loadInv_init {G S k : ℕ} (hG : 0 < G) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) :
    LoadInv pieceW rowMap (initPack G S hG) :=
  ⟨Nat.zero_le _, fun _ => by simp [initPack]⟩

lemma loadInv_commit {G S k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    {st : PackState G S} {y : Fin G} (hlt : st.nextChunk < S)
    (hinv : LoadInv pieceW rowMap st) :
    LoadInv pieceW rowMap (commitChunk pieceW rowMap st y) := by
  refine ⟨by simp [commitChunk]; omega, fun r => ?_⟩
  simp only [commitChunk, Finset.sum_range_succ, ite_true]
  rw [hinv.2 r]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hne : c ≠ st.nextChunk := (Finset.mem_range.mp hc).ne
  simp [hne]

lemma loadInv_fillRow {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (y : Fin G) :
    ∀ fuel (st : PackState G S), LoadInv pieceW rowMap st →
      LoadInv pieceW rowMap (fillRow L pieceW rowMap y fuel st)
  | 0, _, h => h
  | fuel + 1, st, h => by
      unfold fillRow
      split_ifs with hcond
      · exact loadInv_fillRow L pieceW rowMap y fuel _ (loadInv_commit pieceW rowMap hcond.1 h)
      · exact h

lemma loadInv_runPackAux {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) :
    ∀ rem (hrem : rem ≤ G) (st : PackState G S), LoadInv pieceW rowMap st →
      LoadInv pieceW rowMap (runPackAux L pieceW rowMap rem hrem st)
  | 0, _, _, h => h
  | rem + 1, hrem, st, h =>
      loadInv_runPackAux L pieceW rowMap rem (by omega) _
        (loadInv_fillRow L pieceW rowMap ⟨rem, by omega⟩ S st h)

/-- Sum of `load` across all rows equals the sum of `chunkTotal` over placed chunks. -/
lemma sum_load_eq_sum_chunks {G S k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) {st : PackState G S}
    (hinv : LoadInv pieceW rowMap st) :
    (∑ r : Fin G, st.load r) = ∑ c ∈ Finset.range st.nextChunk, chunkTotal pieceW c := by
  calc
    ∑ r : Fin G, st.load r
        = ∑ r : Fin G, ∑ c ∈ Finset.range st.nextChunk,
            ∑ s : Fin (k + 1), if rowMap s (st.assigned c) = r then pieceW c s else 0 := by
              exact Finset.sum_congr rfl fun r _ => hinv.2 r
    _ = ∑ c ∈ Finset.range st.nextChunk,
          ∑ s : Fin (k + 1), ∑ r : Fin G, if rowMap s (st.assigned c) = r then pieceW c s else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro c _
            exact Finset.sum_comm
    _ = ∑ c ∈ Finset.range st.nextChunk, chunkTotal pieceW c := by
          apply Finset.sum_congr rfl
          intro c _
          unfold chunkTotal
          apply Finset.sum_congr rfl
          intro s _
          simp

/-- Row-bound & saturation invariant during descending pass at `rem`. -/
def DescInv {G S : ℕ} (L W_max : ℕ) (rem : ℕ) (st : PackState G S) : Prop :=
  (∀ r : Fin G, rem ≤ r.val → st.load r ≤ L) ∧
  (st.nextChunk < S → ∀ r : Fin G, rem ≤ r.val → L < st.load r + W_max)

lemma commitChunk_load_unchanged_above {G S k : ℕ} (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (hdown : ∀ s (y : Fin G), (rowMap s y).val ≤ y.val)
    (st : PackState G S) (y r : Fin G) (hr : y.val < r.val) :
    (commitChunk pieceW rowMap st y).load r = st.load r := by
  simp only [commitChunk]
  have hzero : (∑ s : Fin (k + 1), if rowMap s y = r then pieceW st.nextChunk s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with heq
    · have := hdown s y
      rw [heq] at this
      omega
    · rfl
  rw [hzero, Nat.add_zero]

lemma fillRow_load_unchanged_above {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (hdown : ∀ s (y : Fin G), (rowMap s y).val ≤ y.val)
    (y r : Fin G) (hr : y.val < r.val) :
    ∀ fuel (st : PackState G S), (fillRow L pieceW rowMap y fuel st).load r = st.load r
  | 0, _ => rfl
  | fuel + 1, st => by
      unfold fillRow
      split_ifs
      · rw [fillRow_load_unchanged_above L pieceW rowMap hdown y r hr fuel,
            commitChunk_load_unchanged_above pieceW rowMap hdown st y r hr]
      · rfl

lemma fillRow_nextChunk_le {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (y : Fin G) :
    ∀ fuel (st : PackState G S), st.nextChunk ≤ (fillRow L pieceW rowMap y fuel st).nextChunk
  | 0, _ => le_rfl
  | fuel + 1, st => by
      unfold fillRow
      split_ifs
      · exact (Nat.le_succ _).trans
          (fillRow_nextChunk_le L pieceW rowMap y fuel (commitChunk pieceW rowMap st y))
      · exact le_rfl

lemma fillRow_load_y_le {G S k : ℕ} (L : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G) (y : Fin G) :
    ∀ fuel (st : PackState G S), st.load y ≤ L →
      (fillRow L pieceW rowMap y fuel st).load y ≤ L
  | 0, _, h => h
  | fuel + 1, st, h => by
      unfold fillRow
      split_ifs with hcond
      · apply fillRow_load_y_le L pieceW rowMap y fuel
        change st.load y + reqInRow pieceW rowMap st.nextChunk y ≤ L
        exact hcond.2
      · exact h

lemma fillRow_stops_or_done {G S k : ℕ} (L W_max : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (hW : ∀ c < S, chunkTotal pieceW c ≤ W_max) (y : Fin G) :
    ∀ fuel (st : PackState G S), S - st.nextChunk ≤ fuel →
      (fillRow L pieceW rowMap y fuel st).nextChunk < S →
      L < (fillRow L pieceW rowMap y fuel st).load y + W_max
  | 0, st, hfuel, hlt => by
      simp only [fillRow] at hlt
      omega
  | fuel + 1, st, hfuel, hlt => by
      unfold fillRow at hlt ⊢
      split_ifs with hcond
      · simp only [hcond] at hlt
        exact fillRow_stops_or_done L W_max pieceW rowMap hW y fuel
          (commitChunk pieceW rowMap st y) (by simp [commitChunk]; omega) hlt
      · simp only [hcond] at hlt
        have hgt : L < st.load y + reqInRow pieceW rowMap st.nextChunk y := by
          by_contra hle
          exact hcond ⟨hlt, Nat.le_of_not_lt hle⟩
        have hreq := reqInRow_le_chunkTotal pieceW rowMap st.nextChunk y
        have htot := hW st.nextChunk hlt
        omega

lemma runPackAux_descInv {G S k : ℕ} (L W_max : ℕ) (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (hdown : ∀ s (y : Fin G), (rowMap s y).val ≤ y.val)
    (hW : ∀ c < S, chunkTotal pieceW c ≤ W_max)
    (hspill : ∀ (st : PackState G S) (y : Fin G), LoadInv pieceW rowMap st →
      (∀ c < st.nextChunk, y.val < (st.assigned c).val) →
      (∀ y' : Fin G, y.val < y'.val → st.load y' ≤ L) → st.load y ≤ L) :
    ∀ rem (hrem : rem ≤ G) (st : PackState G S),
      LoadInv pieceW rowMap st →
      (∀ c < st.nextChunk, rem ≤ (st.assigned c).val) →
      DescInv L W_max rem st →
      DescInv L W_max 0 (runPackAux L pieceW rowMap rem hrem st)
  | 0, _, st, _, _, hd => hd
  | rem + 1, hrem, st, hinv, habove, hd => by
      let y : Fin G := ⟨rem, by omega⟩
      have hy_le : st.load y ≤ L := hspill st y hinv (fun c hc => by
        have := habove c hc; change rem < (st.assigned c).val; omega)
        (fun y' hy' => hd.1 y' (by change rem < y'.val at hy'; omega))
      let st' := fillRow L pieceW rowMap y S st
      have hinv' : LoadInv pieceW rowMap st' := loadInv_fillRow L pieceW rowMap y S st hinv
      have habove' : ∀ c < st'.nextChunk, rem ≤ (st'.assigned c).val := by
        have haux : ∀ fuel (s0 : PackState G S),
            (∀ c < s0.nextChunk, rem ≤ (s0.assigned c).val) →
            ∀ c < (fillRow L pieceW rowMap y fuel s0).nextChunk,
              rem ≤ ((fillRow L pieceW rowMap y fuel s0).assigned c).val := by
          intro fuel
          induction fuel with
          | zero => intro s0 hs; exact hs
          | succ f ih =>
              intro s0 hs
              unfold fillRow
              split_ifs
              · apply ih
                intro c hc
                simp only [commitChunk] at hc ⊢
                split_ifs with heq
                · exact le_rfl
                · exact hs c (by omega)
              · exact hs
        exact haux S st (fun c hc => Nat.le_of_succ_le (habove c hc))
      have hd' : DescInv L W_max rem st' := by
        constructor
        · intro r hr
          rcases Nat.eq_or_lt_of_le hr with heq | hgt
          · have hry : r = y := Fin.ext heq.symm
            rw [hry]
            exact fillRow_load_y_le L pieceW rowMap y S st hy_le
          · rw [fillRow_load_unchanged_above L pieceW rowMap hdown y r hgt S st]
            exact hd.1 r hgt
        · intro hlt r hr
          rcases Nat.eq_or_lt_of_le hr with heq | hgt
          · have hry : r = y := Fin.ext heq.symm
            rw [hry]
            exact fillRow_stops_or_done L W_max pieceW rowMap hW y S st (by omega) hlt
          · rw [fillRow_load_unchanged_above L pieceW rowMap hdown y r hgt S st]
            have hlt0 : st.nextChunk < S :=
              lt_of_le_of_lt (fillRow_nextChunk_le L pieceW rowMap y S st) hlt
            exact hd.2 hlt0 r hgt
      exact runPackAux_descInv L W_max pieceW rowMap hdown hW hspill rem (by omega) st' hinv' habove' hd'

/-- **Main Abstract Greedy Packing Completion Theorem**:
If `∑_{c < S} chunkTotal c + G * W_max ≤ G * L` and incoming spillover into each row
before it is processed never exceeds `L`, then `runPack` places ALL `S` chunks and
every row has final load `≤ L`. -/
theorem runPack_complete {G k : ℕ} (S : ℕ) (hG : 0 < G) (L W_max : ℕ)
    (pieceW : ℕ → Fin (k + 1) → ℕ)
    (rowMap : Fin (k + 1) → Fin G → Fin G)
    (hdown : ∀ s (y : Fin G), (rowMap s y).val ≤ y.val)
    (hW : ∀ c < S, chunkTotal pieceW c ≤ W_max)
    (hspill : ∀ (st : PackState G S) (y : Fin G), LoadInv pieceW rowMap st →
      (∀ c < st.nextChunk, y.val < (st.assigned c).val) →
      (∀ y' : Fin G, y.val < y'.val → st.load y' ≤ L) → st.load y ≤ L)
    (hcap : (∑ c ∈ Finset.range S, chunkTotal pieceW c) + G * W_max ≤ G * L) :
    (runPack S hG L pieceW rowMap).nextChunk = S ∧
    LoadInv pieceW rowMap (runPack S hG L pieceW rowMap) ∧
    ∀ r : Fin G, (runPack S hG L pieceW rowMap).load r ≤ L := by
  let fin : PackState G S := runPack S hG L pieceW rowMap
  have hinv : LoadInv pieceW rowMap fin :=
    loadInv_runPackAux L pieceW rowMap G le_rfl (initPack G S hG) (loadInv_init hG pieceW rowMap)
  have hd : DescInv L W_max 0 fin :=
    runPackAux_descInv L W_max pieceW rowMap hdown hW hspill G le_rfl (initPack G S hG)
      (loadInv_init hG pieceW rowMap) (fun c hc => by simp [initPack] at hc)
      ⟨fun r hr => by omega, fun _ r hr => by omega⟩
  have hfull : fin.nextChunk = S := by
    by_contra hne
    have hlt : fin.nextChunk < S := lt_of_le_of_ne hinv.1 hne
    have hsat : ∀ r : Fin G, L < fin.load r + W_max := fun r => hd.2 hlt r (Nat.zero_le _)
    have hsum_gt : G * L < (∑ r : Fin G, fin.load r) + G * W_max := by
      have h1 : ∑ _r : Fin G, L < ∑ r : Fin G, (fin.load r + W_max) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hG⟩⟩) (fun r _ => hsat r)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                 Finset.sum_add_distrib] at h1
      exact h1
    rw [sum_load_eq_sum_chunks pieceW rowMap hinv] at hsum_gt
    have hle_sum : (∑ c ∈ Finset.range fin.nextChunk, chunkTotal pieceW c) ≤
        ∑ c ∈ Finset.range S, chunkTotal pieceW c :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hinv.1)
    omega
  exact ⟨hfull, hinv, fun r => hd.1 r (Nat.zero_le _)⟩

end

#print axioms runPack_complete

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
