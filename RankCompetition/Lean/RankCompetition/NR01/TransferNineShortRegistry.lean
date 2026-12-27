module

public import RankCompetition.NR01.TransferNineRegistry
public import RankCompetition.NR01.TransferNineShortRank
public import RankCompetition.NR01.TransferNineShortKeys

/-! The same family checker handles both smaller counts.
The candidate list used on any given branch must have
exactly the size of the recovered family. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def shortAccept (x r : ℕ) : Bool :=
  if r%256 = 255 then fiveReject x r
  else if r%256 = 254 then tripleReject x r
  else decide (x%31 = (if r%256 < 87 then 28 else 26) ∧
    perform r 8 x = read shortKeys (r%256))

def shortCheck (t : List (List ℕ)) (m x : ℕ) : Bool :=
  (!((x%31 == 26) || (x%31 == 28))) || decide (9*(m-2) < 4*(x%31)) ||
  (List.range 8).any (fun i => decide (m-2 < (x &&& slot i)%31)) ||
  shortAccept x (record t x)

def Catalogued (W : Submodule ℝ Vector) (b : Vector) :=
  ∃ e : Equiv.Perm Label, ∃ A ∈ roster, (family W b e).image code = A.toFinset

variable {W : Submodule ℝ Vector} {b : Vector} (F : Layer W b)

lemma key_count {i : ℕ} (hn : read shortKeys i ≠ 0) :
    ∃ A ∈ extra, fields A = read shortKeys i ∧ A.length = (if i < 87 then 28 else 26) := by
  have hi : i < 137 := by
    by_contra! h
    have he : shortKeys.length = 9 := by decide
    by_cases ht : 144 ≤ i
    · have hu : shortKeys[i/16]? = none := List.getElem?_eq_none (by omega)
      simp [read,hu] at hn
    have hh : i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hn <;> decide +kernel
  have he : (List.range 137).all (fun j =>
      let A := extra[j]?.getD []
      decide (A.length = (if j < 87 then 28 else 26)) && (fields A == read shortKeys j)) =
      true := by decide +kernel
  have hh := List.all_eq_true.mp he i (List.mem_range.mpr hi)
  have hi' : i < extra.length := by rw [extra_length];exact hi
  simp only [List.getElem?_eq_getElem hi',Option.getD_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  exact ⟨_,List.getElem_mem hi',hh.2,hh.1⟩

lemma short_key {i : ℕ} (h : Mirrors W b (read shortKeys i))
    (hc : Fintype.card (Points W b) = (if i < 87 then 28 else 26)) : Catalogued W b := by
  obtain ⟨e,he⟩ := h
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points W b) by rw [hc];split <;> decide)
  have hn : read shortKeys i ≠ 0 := by
    intro hz
    have hh := he v
    rw [hz] at hh
    simp at hh
  obtain ⟨A,ha,hh,hs⟩ := key_count hn
  refine ⟨e,A,List.mem_append.mpr (.inr ha),eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hj
    obtain ⟨x,rfl⟩ := mem_family.mp hS
    rw [List.mem_toFinset,← fields_test,hh]
    exact he x
  rw [card_image_of_injective _ code_inj,family_size,hc,← hs]
  exact A.toFinset_card_le

include F

lemma short_certificate (e : Equiv.Perm Label) {r : ℕ}
    (ha : shortAccept (word (family W b e)) r = true) : Catalogued W b := by
  unfold shortAccept at ha
  split at ha
  · exact False.elim (no_five F e r ha)
  split at ha
  · exact False.elim (no_triple F e r ha)
  obtain ⟨hs,he⟩ := of_decide_eq_true ha
  rw [word_count _ (regular F e).size,family_size] at hs
  have h : Mirrors W b (word (family W b e)) := mirrors _
  apply short_key (i := r%256) _ hs
  rw [← he]
  exact h.perform r 8 le_rfl

lemma short_check (e : Equiv.Perm Label) (t : List (List ℕ))
    (hr : Ranked (family W b e))
    (hm : 4*Fintype.card (Points W b) ≤ 9*(usingLabel (family W b e) 8).card)
    (hn : Fintype.card (Points W b) = 26 ∨ Fintype.card (Points W b) = 28)
    (ha : shortCheck t ((usingLabel (family W b e) 8).card+2) (word (family W b e)) = true) :
    Catalogued W b := by
  rw [shortCheck,word_count _ (regular F e).size,family_size,Nat.add_sub_cancel] at ha
  have he : (List.range 8).any (fun i =>
      decide ((usingLabel (family W b e) 8).card < (word (family W b e) &&& slot i)%31)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp h
    let j : Label := ⟨i,by have := List.mem_range.mp hi;omega⟩
    exact (hr j).not_gt ((usage _ j (regular F e).size) ▸ of_decide_eq_true hh)
  apply short_certificate F e (r := record t _)
  have hh : (Fintype.card (Points W b) == 26 || Fintype.card (Points W b) == 28) = true := by
    simpa only [Bool.or_eq_true,beq_iff_eq] using hn
  simpa only [he,hh,decide_eq_false hm.not_gt,Bool.false_or,Bool.not_true] using ha

end RankCompetition.NR01.Odd.Nine
