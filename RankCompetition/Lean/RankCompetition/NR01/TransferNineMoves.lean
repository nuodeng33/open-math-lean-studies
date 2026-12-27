module

public import RankCompetition.NR01.TransferNineMovesCheck
public import RankCompetition.NR01.TransferNineTable

/-! Decode the supports and the increasing list of all\nneighboring vertex indices. The geometric condition\nuses the code of a five-element union. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

namespace MoveOps

lemma count_bits (s : Finset (Fin 9)) : (code s).bitIndices.length = s.card := by
  unfold code pack
  rw [Nat.bitIndices_sum_map_two_pow (s.image Fin.val).sortedLT_sort,length_sort,
    card_image_of_injective _ Fin.val_injective]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma fives_test {a : ℕ} (ha : a < 512) :
    fives.testBit a = true ↔ a.bitIndices.length = 5 := by
  have ht : (List.range 512).all
      (fun t => fives.testBit t == (t.bitIndices.length == 5)) = true := by decide +kernel
  rw [beq_iff_eq.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr ha)),beq_iff_eq]

lemma in_range (p : Fin 276) (i : Fin (row p).length) : i.val < maskCount p.val :=
  lt_of_lt_of_eq i.isLt (show (row p).length = maskCount p.val from row_size p.val p.isLt)

theorem order (p : Fin 276) (i : Fin (row p).length) :
    (List.range 5).map (moves p.val i.val) = neighbors p.val i.val :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (correct p)).2 _
    (List.mem_range.mpr (in_range p i)))

lemma union_lt (p i j : ℕ) : tile p i ||| tile p j < 512 :=
  Nat.or_lt_two_pow (n := 9) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

end MoveOps

theorem tile_eq (p : Fin 276) (i : Fin (row p).length) : tile p.val i.val = (row p).get i := by
  have he : row p = (List.range (maskCount p.val)).map (tile p.val) :=
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (MoveOps.correct p)).1).symm
  rw [List.get_eq_getElem,List.getElem_of_eq he i.isLt,List.getElem_map,List.getElem_range]

theorem moves_ordered (p : Fin 276) (i : Fin (row p).length) :
    ((List.range 5).map (moves p.val i.val)).Pairwise (· < ·) := by
  rw [MoveOps.order p i,MoveOps.neighbors]
  exact List.pairwise_lt_range.filter _

theorem moves_iff (p : Fin 276) (i : Fin (row p).length) (j : ℕ) :
    (∃ k : ℕ, k < 5 ∧ moves p.val i.val k = j) ↔
    j < (row p).length ∧ (tile p.val i.val ||| tile p.val j).bitIndices.length = 5 := by
  have h : (row p).length = maskCount p.val := row_size _ p.isLt
  have hm := List.mem_map (b := j) (f := moves p.val i.val) (l := List.range 5)
  rw [MoveOps.order p i,MoveOps.neighbors,List.mem_filter,List.mem_range,
    MoveOps.fives_test (MoveOps.union_lt _ _ _)] at hm
  simp only [List.mem_range] at hm
  rw [← h] at hm
  exact hm.symm

theorem moves_complete (p : Fin 276) (i j : Fin (row p).length)
    (h : ∃ s : Finset (Fin 9), s.card = 5 ∧ code s = tile p.val i.val ||| tile p.val j.val) :
    ∃ k : ℕ, k < 5 ∧ moves p.val i.val k = j.val := by
  obtain ⟨s,hs,he⟩ := h
  refine (moves_iff p i j.val).mpr ⟨j.isLt,?_⟩
  rw [← he,MoveOps.count_bits,hs]

end RankCompetition.NR01.Odd.Nine
