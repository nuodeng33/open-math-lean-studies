module

public import RankCompetition.NR01.TransferNineWord
public import RankCompetition.NR01.TransferNineParity

/-! For each triple record its one-label enlargements.
Taking exclusive-or across those records realizes the
parity rule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def crown (t : ℕ) : ℕ :=
  (List.range 9).foldr (fun i a =>
    if t.testBit i then a else (2^(5*(2^i ||| t))) ||| a) 0

def columns (L : List ℕ) : ℕ := L.foldr (fun t a => crown t ^^^ a) 0

lemma test_crown (T : Pattern) (j : ℕ) :
    (crown (code T)).testBit j = true ↔ ∃ i ∉ T, index (insert i T) = j := by
  have he (L : List ℕ) :
      ((L.foldr (fun i a => if (code T).testBit i then a else
        (2^(5*(2^i ||| code T))) ||| a) 0 : ℕ)).testBit j = true ↔
      ∃ k ∈ L, (code T).testBit k ≠ true ∧ 5*(2^k ||| code T) = j := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases h : (code T).testBit a = true
      · simp [h,ih]
      simp [h,ih,Nat.testBit_or,Nat.testBit_two_pow]
  rw [crown,he]
  constructor
  · rintro ⟨i,hi,hn,h⟩
    let k : Label := ⟨i,List.mem_range.mp hi⟩
    exact ⟨k,fun h' => hn ((test_code _ _).mpr h'),by rw [index,code_insert];exact h⟩
  rintro ⟨i,hn,h⟩
  rw [index,code_insert] at h
  exact ⟨i.val,List.mem_range.mpr i.isLt,fun h' => hn ((test_code _ _).mp h'),h⟩

lemma test_columns (L : List ℕ) (hL : L.Nodup) (j : ℕ) :
    (columns L).testBit j = true ↔
      Odd (L.toFinset.filter fun t => (crown t).testBit j = true).card := by
  induction L with
  | nil => simp [columns]
  | cons t L ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hL
    have hnot : t ∉ (L.toFinset.filter fun t => (crown t).testBit j = true) :=
      fun h => hn (List.mem_toFinset.mp (mem_filter.mp h).1)
    change (crown t ^^^ columns L).testBit j = true ↔ _
    rw [Nat.testBit_xor,List.toFinset_cons,filter_insert]
    cases he : (crown t).testBit j
    · simpa [he] using ih hu
    simp [card_insert_of_notMem hnot,Nat.odd_add_one,← ih hu]

lemma crown_hit {T S : Pattern} (ht : T.card = 3) (hs : S.card = 4) :
    (crown (code T)).testBit (index S) = true ↔ T ⊆ S := by
  rw [test_crown]
  constructor
  · rintro ⟨i,_,h⟩
    rw [← index_inj h]
    exact subset_insert _ _
  intro h
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (by omega : T.card < S.card)
  exact ⟨i,hn,congrArg index (eq_of_subset_of_card_le (insert_subset hi h)
    (by rw [hs,card_insert_of_notMem hn,ht]))⟩

end RankCompetition.NR01.Odd.Nine
