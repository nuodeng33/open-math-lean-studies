module

public import RankCompetition.NR01.TransferException
public import RankCompetition.NR01.TransferBlocks

/-! A product bound for sets of words. Restrictions to any pair
of three-letter positions have to miss a word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
variable {I : Type*} [DecidableEq I]

lemma erase_block_bound (A : Finset (Finset I))
    {S : Finset (Finset I)} {B : Finset I} (hb : B ∈ S) (h₃ : B.card ≠ 3)
    (hi : (restriction A B).card ≤ B.card)
    (h : 4 * (restriction A ((S.erase B).biUnion id)).card ≤
      budget ((∑ D ∈ S.erase B, D.card) + 1)) :
    4 * (restriction A (S.biUnion id)).card ≤ budget ((∑ D ∈ S, D.card) + 1) := by
  let T := (S.erase B).biUnion id
  have he : S.biUnion id = B ∪ T := by
    unfold T
    change S.biUnion id = id B ∪ (S.erase B).biUnion id
    rw [← biUnion_insert,insert_erase hb]
  rw [he,← add_sum_erase S _ hb,add_assoc,add_comm B.card]
  calc
    _ ≤ 4 * (B.card * (restriction A T).card) :=
      Nat.mul_le_mul_left _ ((restrict_union A B T).trans (Nat.mul_le_mul_right _ hi))
    _ = B.card * (4 * (restriction A T).card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans (budget_branch_add _ _ h₃)

lemma erase_pair_bound (A : Finset (Finset I))
    {S : Finset (Finset I)} {B C : Finset I} (hb : B ∈ S) (hc : C ∈ S.erase B)
    (hb' : B.card = 3) (hc' : C.card = 3) (hi : (restriction A (B ∪ C)).card ≤ 8)
    (h : 4 * (restriction A (((S.erase B).erase C).biUnion id)).card ≤
      budget ((∑ D ∈ (S.erase B).erase C, D.card) + 1)) :
    4 * (restriction A (S.biUnion id)).card ≤ budget ((∑ D ∈ S, D.card) + 1) := by
  let T := ((S.erase B).erase C).biUnion id
  let m := ∑ D ∈ (S.erase B).erase C, D.card
  have he : S.biUnion id = (B ∪ C) ∪ T := by
    unfold T
    change S.biUnion id = (id B ∪ id C) ∪ ((S.erase B).erase C).biUnion id
    rw [union_assoc,← biUnion_insert,insert_erase hc,← biUnion_insert,insert_erase hb]
  have hu : (∑ D ∈ S, D.card) + 1 = m + 1 + 2 + 2 + 2 := by
    unfold m
    rw [← add_sum_erase S _ hb,← add_sum_erase _ _ hc,hb',hc']
    omega
  rw [he,hu,budget_add_two,budget_add_two,budget_add_two]
  have hx := (restrict_union A (B ∪ C) T).trans (Nat.mul_le_mul_right _ hi)
  change 4 * (restriction A T).card ≤ budget (m+1) at h
  omega

lemma partial_bound (A : Finset (Finset I)) (S : Finset (Finset I))
    (hs : ∀ B ∈ S, (restriction A B).card ≤ B.card)
    (hp : ∀ B ∈ S, ∀ C ∈ S, B ≠ C → B.card = 3 → C.card = 3 →
      (restriction A (B ∪ C)).card ≤ 8) :
    4 * (restriction A (S.biUnion id)).card ≤ budget ((∑ D ∈ S, D.card) + 1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hi (T) (ht : T ⊂ S) := ih T ht (fun B hB => hs B (ht.1 hB))
      (fun B hB C hC => hp B (ht.1 hB) C (ht.1 hC))
    by_cases he : ∃ B ∈ S, B.card ≠ 3
    · obtain ⟨B,hb,hb'⟩ := he
      exact erase_block_bound A hb hb' (hs _ hb) (hi _ (erase_ssubset hb))
    push Not at he
    rcases S.eq_empty_or_nonempty with rfl|⟨B,hb⟩
    · have hc : (restriction A ∅).card ≤ 1 := by
        apply card_le_one.mpr
        intro s hs u hu
        obtain ⟨v,_,rfl⟩ := mem_image.mp hs
        obtain ⟨w,_,rfl⟩ := mem_image.mp hu
        simp
      simpa [budget] using hc
    rcases (S.erase B).eq_empty_or_nonempty with hh|⟨C,hc⟩
    · have h₃ := he B hb
      have hu := hs B hb
      rw [← insert_erase hb,hh]
      simp [h₃,budget]
      omega
    have hc' := (mem_erase.mp hc).2
    have ht : (S.erase B).erase C ⊂ S := (erase_ssubset hc).trans (erase_ssubset hb)
    exact erase_pair_bound A hb hc (he B hb) (he C hc')
      (hp B hb C hc' (mem_erase.mp hc).1.symm (he B hb) (he C hc')) (hi _ ht)

theorem restrictions_bound [Fintype I] {A : Finset (Finset I)} {S : Finset (Finset I)}
    (h : Partition S) (hs : ∀ B ∈ S, (restriction A B).card ≤ B.card)
    (hp : ∀ B ∈ S, ∀ C ∈ S, B ≠ C → B.card = 3 → C.card = 3 →
      (restriction A (B ∪ C)).card ≤ 8) :
    8 * A.card^2 ≤ (8 + Fintype.card I % 2) * 2^(Fintype.card I) := by
  have he := partial_bound A S hs hp
  rw [h.1,Partition.total S h,show restriction A univ = A by simp [restriction]] at he
  exact budget_equivalence.mpr he

end RankCompetition.NR01.Transfer
